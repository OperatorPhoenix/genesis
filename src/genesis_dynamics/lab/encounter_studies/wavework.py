"""Five-tick paired reciprocal wave experiment on a periodic five-cube."""

import numpy as np

from .scalar_clock import put
from .triggerport import SH, O, R, Rows, U, V, contrast, law, require, write


class Reciprocal(Rows):
    def __init__(self):
        self.n = 0
        self.terms = []
        self.ref = self.take(8)
        self.fill = self.take(12)
        for dst in range(self.fill, self.fill + 12):
            self.baseline(dst)
            self.shunt(dst, 36)
        for dst in range(self.ref, self.fill, 2):
            self.copy(dst, self.ref + 4)
        self.banks = [self.pairs(n) for n in (6, 12, 9, 9, 10)]
        a, b, c, d, e = self.banks
        for src, dst in zip(self.banks, self.banks[1:], strict=False):
            for j in range(6):
                self.copy(dst + 2 * j, src + 2 * j)
        for j in range(3):
            for part in range(2):
                taps = [
                    (a + 2 * j, 1, tuple(map(int, v)))
                    for v in [*V[3 * part : 3 * part + 3], O]
                ]
                self.ordinary(b + 12 + 4 * j + 2 * part, taps)
            self.ordinary(
                c + 12 + 2 * j,
                [(b + 12 + 4 * j + 2 * h, 2 if j == 2 else 1) for h in range(2)],
            )
            self.copy(a + 6 + 2 * j, e + 2 * j)
        for j in range(2):
            self.copy(d + 12 + 2 * j, c + 12 + 2 * j)
            self.copy(e + 12 + 2 * j, d + 12 + 2 * j)
        self.ordinary(e + 18, [(d + 4, 4), (d + 10, 2)])
        self.ordinary(a + 4, [(e + 16, 8), (e + 18, -8)])
        for rail in range(2):
            sign = (-1) ** rail
            dst = d + 16 + rail
            self.baseline(dst)
            self.linear(dst, c + 4, 4 * sign)
            self.linear(dst, c + 16, 4 * sign)
            for j in (0, 2):
                self.product(dst, c + j, c + 12 + j, sign * 2)
            self.shunt(dst, 14, 39)
            dst = e + 16 + rail
            self.baseline(dst)
            self.linear(dst, d + 16, 4 * sign)
            for j in (0, 2):
                x = d + j
                for h in (0, 1):
                    for i, k, m in ((0, 0, -3), (1, 1, -3), (0, 1, 6)):
                        self.tap(dst, m * (-1) ** h, (self.ref + h, x + i, x + k))
                self.tap(dst, 8, (x, x + 1), 0)
            self.shunt(dst, 22, 33)
            self.tap(dst, 7, (self.fill,) * 3, 0)
            for j in (0, 2):
                dst = a + j + rail
                self.baseline(dst)
                self.linear(dst, e + 12 + j, 8 * sign)
                self.linear(dst, e + 6 + j, -4 * sign)
                self.product(dst, e + j, e + 16, 4 * sign)
                self.shunt(dst, 6, 39)

    def product(self, dst, x, y, w):
        for i in (0, 1):
            for j in (0, 1):
                self.tap(dst, w * (-1) ** (i + j), (x + i, y + j))

    def compile(self):
        spec = law.HomogeneousLatticeSpec(
            shape=SH,
            terms=tuple(self.terms),
            config=law.ArcheConfig.relaxed(n_species=self.n),
            n_species=self.n,
            name="wavework",
        )
        csr = spec.compile()
        audit = law.ConstraintAuditor.audit(
            csr, spec=spec, strict=True, u_schedule=[None, None]
        )
        require(audit["passed"], "strict reciprocal audit")
        return law.FastCSRStepperF64(csr), {
            "sha": csr.csr_sha256,
            "audit": audit,
            "species": self.n,
            "terms": len(self.terms),
        }

    def blank(self):
        raw = np.full((*SH, self.n), U)
        raw[..., :8] += R * np.array([1, -1] * 4)
        return raw


def average(x):
    return (2 * x + sum(np.roll(x, h, i) for i in range(3) for h in [-1, 1])) / 8


def section(state):
    cur, lag = np.split(state, 2, axis=-1)
    z = cur[..., :2]
    f = cur[..., 2:]
    b = average(cur) * [0.5, 0.5, 1.0]
    bz = b[..., :2]
    n = f + b[..., 2:] + (z * bz).sum(-1, keepdims=True)
    t = n / (1 - (z * z).sum(-1, keepdims=True))
    parts = np.stack(
        [
            (cur + sum(np.roll(cur, -d, (0, 1, 2)) for d in V[j : j + 3])) / 4
            for j in (0, 3)
        ],
        axis=-1,
    ).reshape((*SH, 6))
    nxt = 2 * np.concatenate([bz + t * z, t - f], axis=-1) - lag
    return [
        np.concatenate([state, parts], -1),
        np.concatenate([state, b], -1),
        np.concatenate([state, bz, n], -1),
        np.concatenate([state, bz, t, f + lag[..., 2:] / 2], -1),
        np.concatenate([nxt, cur], -1),
    ]


def energy(x):
    cur, old = np.split(x, 2, axis=-1)
    h = cur**2 + old**2 - cur * average(old) * [1, 1, 2]
    hz = h[..., :2].sum()
    hf = h[..., 2].sum()
    mix = (
        -2 * ((cur[..., 2] + old[..., 2]) * (cur[..., :2] * old[..., :2]).sum(-1)).sum()
    )
    charge = (old[..., 0] * cur[..., 1] - old[..., 1] * cur[..., 0]).sum()
    return {
        "hz": hz,
        "hf": hf,
        "interaction": mix,
        "total": hz + hf + mix,
        "charge": charge,
        "z2": (cur[..., :2] ** 2).sum(),
        "f2": (cur[..., 2] ** 2).sum(),
        "f_sum": cur[..., 2].sum(),
    }


def trial(g, step, name, a, hand, field, sections=48):
    x = np.zeros((*SH, 6))
    x[O] = [a, 0, 0, 0.5 * a, -hand * np.sqrt(3) * a / 2, 0]
    if field:
        i, j, k = np.indices(SH)
        x[..., 2] = x[..., 5] = 0.001 * (
            np.cos(2 * np.pi * i / 5) + np.sin(2 * np.pi * (j + k) / 5)
        )
    initial_lag = x[..., 3:].tolist()
    zero = g.blank()
    raw = zero.copy()
    put(raw, g.banks[0], x)
    rows = []
    peaks = np.zeros(5)
    low = raw.min()
    old = None
    for n in range(sections + 1):
        w = contrast(raw, g.banks[0], 6)
        row = energy(w)
        row.update(section=n, origin=w[O].tolist(), state=w[..., :3].tolist())
        if old is not None:
            cur = w[..., 3:5]
            work = (
                (w[..., 2] - old[..., 5]) * (cur * (w[..., :2] + old[..., 3:5])).sum(-1)
            ).sum()
            row["field_work"] = work
            row["work_residual"] = abs(row["hf"] - rows[-1]["hf"] - work)
        rows.append(row)
        old = w
        if n == sections:
            break
        for h, stage in enumerate(section(x)):
            ref = zero.copy()
            put(ref, g.banks[(h + 1) % 5], stage)
            raw = step.step(raw.ravel()).reshape(raw.shape)
            peaks[h] = max(peaks[h], abs(raw - ref).max())
            low = min(low, raw.min())
        x = stage
    drift = {
        key: max(abs(r[key] - rows[0][key]) for r in rows)
        for key in ["total", "charge"]
    }
    work_err = max(r["work_residual"] for r in rows[1:])
    work_range = [
        min(r["field_work"] for r in rows[1:]),
        max(r["field_work"] for r in rows[1:]),
    ]
    print(name, peaks, low, drift, work_range, work_err)
    require(
        low > 0 and max(peaks) < 1e-10 and max(*drift.values(), work_err) < 1e-12,
        "native reciprocal balances",
    )
    if a:
        require(max(map(abs, work_range)) > 1e-12, "field exchange")
    return {
        "name": name,
        "a": a,
        "hand": hand,
        "diffuse": field,
        "initial_lag": initial_lag,
        "raw_min": low,
        "peak": peaks.tolist(),
        "drift": drift,
        "work_range": work_range,
        "work_error": work_err,
        "rows": rows,
    }


def main():
    g = Reciprocal()
    step, graph = g.compile()
    print(graph["sha"], g.n, len(g.terms))
    tests = [
        ("blank", 0, 0, False),
        ("right", 0.01, 1, False),
        ("left", 0.01, -1, False),
        ("real", 0.01, 0, False),
        ("small", 0.005, 1, False),
        ("field", 0, 0, True),
        ("mixed", 0.01, 1, True),
    ]
    runs = [trial(g, step, *args) for args in tests]
    write(
        "wavework",
        {
            "graph": graph,
            "tests": runs,
            "scope": "Periodic five-cube, five native ticks per section, one bank, nominal controls. State order x,y,F. Initial lag listed separately. No long-time inference.",
        },
    )


if __name__ == "__main__":
    main()
