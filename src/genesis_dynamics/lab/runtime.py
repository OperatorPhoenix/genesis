"""Fixed-step, autonomous float64 runtime. Observations and replay are isolated."""

import hashlib

import numpy as np

from . import polarization as pol
from .kernel import PIN, law, obs
from .worlds import CARRIERS, configuration, initial

MAX_TICKS = 100000


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(z):
    return hashlib.sha256(z.astype("<f8", copy=False).tobytes()).hexdigest()


def winding(z):
    """Clockwise screen order. Return None for undefined contours, including antipodal edges."""
    v = z[:, 0] + 1j * z[:, 1]
    if np.min(np.abs(v)) < 1e-10:
        return None
    d = np.angle(np.roll(v, -1) * v.conj())
    if np.any(np.abs(np.abs(d) - np.pi) < 1e-10):
        return None
    return int(np.rint(d.sum() / (2 * np.pi)))


def measure(world, z):
    field = z[..., :1] if world in ("well", "glider") else z[..., :2]
    if world in pol.NAMES + CARRIERS + ("momentum", "return"):
        field = z
    cutoff = {"well": 0.05, "glider": 0.1}.get(world, 1e-3)
    out = {
        "cutoff": cutoff,
        "active": int(np.count_nonzero(np.linalg.norm(field, axis=-1) >= cutoff)),
        "peak": float(abs(field).max()),
        "centers": [],
        "q": None,
        "gap": None,
    }
    if world in ("momentum", "return"):
        from .momentum import read

        out["drift"] = read(z[:, :4])
    if world in CARRIERS:
        from .carrier import read

        out["polarization"] = read(z)
    if world in pol.NAMES:
        out["polarization"] = pol.read(z)
    if world == "graph":
        return out
    segment = obs.segment_components_1d if z.ndim == 2 else obs.segment_components_2d
    parts = segment(field, threshold=cutoff)
    out["centers"] = [np.atleast_1d(p.com).tolist() for p in parts]
    if z.ndim == 2 and len(parts) == 2:
        out["gap"] = abs(
            float(obs.wrap_delta(parts[1].com - parts[0].com, len(z), True))
        )
    if world == "square":
        out["q"] = winding(z[[5, 5, 6, 6], [5, 6, 6, 5]])
        out["loop"] = [5, 5]
    if world in ("roller", "buffered"):
        # No trajectory prediction. Pick the strongest minimum corner magnitude.
        magnitude = np.linalg.norm(field, axis=2)
        scores = np.minimum.reduce(
            [
                np.roll(magnitude, off, axis=(0, 1))
                for off in ((0, 0), (0, -1), (-1, -1), (-1, 0))
            ]
        )
        if scores.max() >= cutoff:
            i, j = map(int, np.unravel_index(scores.argmax(), scores.shape))
            ni, nj = (i + 1) % z.shape[0], (j + 1) % z.shape[1]
            out["loop"] = [i, j]
            out["q"] = winding(field[[i, i, ni, ni], [j, nj, nj, j]])
    return out


class Universe:
    def __init__(self, **settings):
        self.config = configuration(**settings)
        self.csr, self.stepper, self.start = initial(**self.config)
        self.shape = self.start.shape
        self.z = self.start.copy()
        self.tick = self.end = 0
        self.events = []
        self.checkpoints = {0: self.start.copy()}
        self.reused = 0

    def _step(self, z):
        return self.stepper.step(z.ravel()).reshape(self.shape)

    def _write(self, z, e):
        z.reshape(-1, self.shape[-1])[e["site"]] = e["values"]

    def edit(self, site, values):
        require(
            type(site) == int and 0 <= site < self.z.size // self.shape[-1],
            "Bad receiver index",
        )
        v = np.array(values, dtype=float)
        require(
            v.shape == (self.shape[-1],) and np.all(np.abs(v) <= 1),
            "Use a finite value in [−1,1] per channel",
        )
        require(len(self.events) < 1024, "Event capacity reached")
        e = {"tick": self.tick, "site": site, "values": v.tolist()}
        self.events = [a for a in self.events if a["tick"] <= self.tick] + [e]
        self.end = self.tick
        self._write(self.z, e)
        self.checkpoints = {t: z for t, z in self.checkpoints.items() if t < self.tick}
        self.checkpoints[self.tick] = self.z.copy()

    def frames(self, start, end):
        """Inclusive. A checkpoint includes all same-tick edits."""
        require(0 <= start <= end <= self.end, "Outside recorded interval")
        t = max(t for t in self.checkpoints if t <= start)
        z = self.checkpoints[t].copy()
        edits = {}
        for e in self.events:
            if t < e["tick"] <= end:
                edits.setdefault(e["tick"], []).append(e)
        seq = []
        while t <= end:
            if t >= start:
                seq.append(z)
            if t == end:
                break
            t += 1
            z = self._step(z)
            for event in edits.get(t, []):
                self._write(z, event)
        return seq

    def seek(self, t):
        require(type(t) == int, "Integer tick required")
        self.z = self.frames(t, t)[0]
        self.tick = t

    def advance(self, n=1, *, reduce=True):
        require(
            type(n) == int and 0 <= n <= MAX_TICKS - self.tick,
            "Requested tick outside history budget",
        )
        if self.tick < self.end:
            replay = min(n, self.end - self.tick)
            self.seek(self.tick + replay)
            n -= replay
        # For a repeated full byte state, the autonomous future is periodic.
        # No particle detector or tolerance is used for skipping.
        seen = {}
        while n:
            if reduce and n >= 2 and len(seen) < 256:
                key = self.z.tobytes()
                if key in seen:
                    period = self.tick - seen[key]
                    skipped = n // period * period
                    if skipped:
                        self.tick += skipped
                        self.reused += skipped
                        n -= skipped
                        self.checkpoints[self.tick] = self.z.copy()
                        continue
                else:
                    seen[key] = self.tick
            self.z = self._step(self.z)
            self.tick += 1
            n -= 1
            if self.tick % 64 == 0:
                self.checkpoints[self.tick] = self.z.copy()
        self.end = self.tick

    def fork(self):
        other = Universe(**self.config)
        other.events = [e for e in self.events if e["tick"] <= self.tick]
        other.checkpoints = {
            t: z.copy() for t, z in self.checkpoints.items() if t <= self.tick
        }
        other.z = self.z.copy()
        other.tick = other.end = self.tick
        return other

    def export(self):
        return {
            "version": 1,
            "kernel": PIN,
            "config": self.config,
            "csr": self.csr.csr_sha256,
            "start": digest(self.start),
            "events": self.events,
            "tick": self.tick,
            "end": self.end,
            "state": digest(self.z),
            "last": digest(self.frames(self.end, self.end)[0]),
        }

    @classmethod
    def restore(cls, record):
        require(
            record["version"] == 1 and record["kernel"] == PIN, "Wrong replay version"
        )
        u = cls(**record["config"])
        require(
            record["csr"] == u.csr.csr_sha256 and record["start"] == digest(u.start),
            "Wiring or initialization changed",
        )
        require(
            len(record["events"]) <= 1024
            and 0 <= record["tick"] <= record["end"] <= MAX_TICKS,
            "Invalid history",
        )
        for e in record["events"]:
            u.advance(e["tick"] - u.tick)
            u.edit(e["site"], e["values"])
        u.advance(record["end"] - u.tick)
        require(digest(u.z) == record["last"], "End-state mismatch")
        u.seek(record["tick"])
        require(digest(u.z) == record["state"], "Playhead mismatch")
        return u

    def inspect(self, site, channel):
        row = site * self.shape[-1] + channel
        require(
            0 <= channel < self.shape[-1] and 0 <= row < self.csr.n_coords,
            "Unknown coordinate",
        )
        z = self.z.ravel()
        terms = []
        for k in range(int(self.csr.row_off[row]), int(self.csr.row_off[row + 1])):
            sign, m = law.decode_edge_meta(int(self.csr.edges["meta"][k]))
            fs = law.edge_factors(self.csr.edges, k)
            value = float(m * np.prod(z[list(fs)]))
            terms.append(
                {
                    "factors": [int(f) for f in fs],
                    "sign": int(sign),
                    "m": int(m),
                    "signal": sign * value,
                    "load": abs(value),
                }
            )
        return {
            "row": row,
            "terms": terms,
            "next": float(self._step(self.z).ravel()[row]),
        }


class Lab:
    def __init__(self, **opts):
        self.u = Universe(**opts)
        self.control = None
        self.at = None

    def fork(self):
        self.control = self.u.fork()
        self.at = self.u.tick

    def payload(self):
        u = self.u
        w = u.config["world"]
        d = {
            "config": u.config,
            "tick": u.tick,
            "end": u.end,
            "shape": u.shape,
            "csr": u.csr.csr_sha256,
            "state": u.z.reshape(-1, u.shape[-1]).tolist(),
            "metrics": measure(w, u.z),
            "edits": len(u.events),
            "reused": u.reused,
            "at": self.at,
            "events": [e["tick"] for e in u.events],
        }
        if u.z.ndim == 2 and w != "graph":
            d["history"] = [
                a[:, 0].tolist() for a in u.frames(max(0, u.tick - 63), u.tick)
            ]
        if self.control and u.tick >= self.at:
            c = self.control
            if u.tick > c.end:
                c.advance(u.tick - c.tick)
            elif u.tick != c.tick:
                c.seek(u.tick)
            d["control"] = c.z.reshape(-1, c.shape[-1]).tolist()
            d["delta"] = float(abs(c.z - u.z).max())
            d["changed"] = int(
                np.count_nonzero(np.any(np.abs(c.z - u.z) > 1e-9, axis=-1))
            )
        if w == "graph":
            d["edges"] = [
                [int(f), i]
                for i, row in enumerate(u.csr.incoming_terms_exact())
                for _, _, fs in row
                for f in fs
            ]
        return d
