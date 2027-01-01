"""Four native ticks per section. Paired free wave, storage and scalar diffusion."""

import numpy as np

from .triggerport import BAR, SH, C, O, R, Rows, U, V, contrast, law, require, write

REST = (np.eye(8)[6] - np.eye(8)[7]) / np.sqrt(2)
AXES = (0, 1, 2)
SECOND = (2, 0, 0)


class Clock(Rows):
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
        self.bank = [self.pairs(16) for _ in range(4)]
        a, b, c, d = self.bank
        self.f = self.pairs(1)
        self.old = self.pairs(2)
        self.y = self.take(3)
        self.sq = self.pairs(16)
        self.avg = self.pairs(2)
        self.avg2 = self.pairs(2)
        self.groups = self.pairs(4)
        self.half = self.pairs(1)
        for i in range(8):
            off = tuple(map(int, -V[i]))
            self.ordinary(
                b + 2 * BAR[i], [(a + 2 * j, int(C[i, j]), off) for j in range(8)]
            )
            self.copy(b + 16 + 2 * i, a + 16 + 2 * i)
            self.rotate(a + 2 * i, d + 16 + 2 * i, d + 2 * i, self.y, 1)
            self.rotate(a + 16 + 2 * i, d + 2 * i, d + 16 + 2 * i, self.y, -1)
        for j in range(16):
            self.copy(c + 2 * j, b + 2 * j)
            self.copy(d + 2 * j, c + 2 * j, -4 if j < 8 else 4)
            x = a + 2 * j
            for rail in range(2):
                dst = self.sq + 2 * j + rail
                sign = (-1) ** rail
                self.baseline(dst)
                self.tap(dst, 4 * sign, (x, x))
                self.tap(dst, 4 * sign, (x + 1, x + 1))
                self.tap(dst, -8 * sign, (x, x + 1))
                self.shunt(dst, 30, 39)
        for j in range(4):
            self.ordinary(
                self.groups + 2 * j, [(self.sq + 8 * j + 2 * i, 4) for i in range(4)]
            )
        for j in range(2):
            self.ordinary(
                self.avg + 2 * j,
                [(self.f, 1, tuple(map(int, v))) for v in [*V[3 * j : 3 * j + 3], O]],
            )
            self.copy(self.avg2 + 2 * j, self.avg + 2 * j)
        self.ordinary(
            self.half,
            [(self.groups + 2 * i, 2) for i in range(4)]
            + [(self.avg2 + 2 * i, 1) for i in range(2)],
        )
        self.copy(self.f, self.half, 8)
        self.copy(self.old, self.f)
        self.copy(self.old + 2, self.old)
        self.copy(self.y + 1, self.old + 2)
        for j, w in enumerate([8, -8, 0, -8]):
            if w:
                self.tap(self.y, w, (self.ref + j,))
        self.tap(self.y, 8, (self.ref + 2,), 0)
        self.shunt(self.y, 20)
        self.linear(self.y, self.old + 2, 4)

    def compile(self):
        spec = law.HomogeneousLatticeSpec(
            shape=SH,
            terms=tuple(self.terms),
            config=law.ArcheConfig.relaxed(n_species=self.n),
            n_species=self.n,
            name="scalar_clock",
        )
        csr = spec.compile()
        audit = law.ConstraintAuditor.audit(
            csr, spec=spec, strict=True, u_schedule=[None, None]
        )
        require(audit["passed"], "strict scalar graph")
        return law.FastCSRStepperF64(csr), {
            "sha": csr.csr_sha256,
            "audit": audit,
            "species": self.n,
            "terms": len(self.terms),
        }

    def blank(self):
        x = np.full((*SH, self.n), U)
        x[..., :8] += R * np.array([1, -1] * 4)
        x[..., self.y] = 0
        return x


def put(x, index, a):
    x[..., index : index + 2 * a.shape[-1] : 2] += a
    x[..., index + 1 : index + 2 * a.shape[-1] : 2] -= a


def section(w, f):
    z, p = np.split(w, 2, axis=-1)
    coin = z.sum(-1, keepdims=True) / 4 - z
    moved = np.stack([np.roll(coin[..., BAR[j]], -V[j], AXES) for j in range(8)], -1)
    c = (1 - f**2) / (1 + f**2)
    s = 2 * f / (1 + f**2)
    nxt = np.concatenate([c * p - s * moved, c * moved + s * p], -1)
    square = 2 * w**2
    means = np.concatenate(
        [(f + sum(np.roll(f, -h, AXES) for h in V[i : i + 3])) / 4 for i in (0, 3)], -1
    )
    groups = square.reshape((*w.shape[:3], 4, 4)).sum(-1)
    return (
        np.concatenate([moved, p], -1),
        square,
        means,
        groups,
        nxt,
        means.mean(-1, keepdims=True) + groups.sum(-1, keepdims=True),
    )


def trial(g, step, name, amp, phase=0, other=0, wave=False, count=48):
    zero = g.blank()
    w = np.zeros((*SH, 16))
    w[O][phase * 8 : phase * 8 + 8] = amp * (np.ones(8) / np.sqrt(8) if wave else REST)
    w[SECOND][:8] = other * REST
    sites = [O, (1, 0, 0), (1, 1, 0), (0, 1, 0)]
    if name == "square":
        for site, i, j in zip(sites, [0, 2, 1, 3], [2, 1, 3, 0], strict=True):
            w[site][:8] = amp * (REST + (np.eye(8)[i] - np.eye(8)[j]) / np.sqrt(2))
    f = np.zeros((*SH, 1))
    raw = zero.copy()
    put(raw, g.bank[0], w)
    budget = (w * w).sum()
    full = np.zeros((21, 21, 21, 16))
    full[10:15, 10:15, 10:15] = w
    scalar = np.zeros((21, 21, 21, 1))
    errors = np.zeros(4)
    rows = []
    angle = phase * np.pi / 2
    for n in range(count + 1):
        obs = contrast(raw, g.bank[0], 16)
        val = contrast(raw, g.f, 1)
        row = {
            "section": n,
            "stock": (obs * obs).sum(),
            "sum_f": val.sum(),
            "max_f": val.max(),
            "f0": val[O][0],
            "f2": val[SECOND][0],
            "clock0": obs[O].reshape(2, 8) @ REST,
            "clock2": obs[SECOND].reshape(2, 8) @ REST,
            "away_stock": (obs * obs).sum() - obs[O] @ obs[O],
            "error": max(abs(obs - w).max(), abs(val - f).max()),
        }
        for key in ("clock0", "clock2"):
            row[key] = row[key].tolist()
        if not wave:
            row["phase_error"] = np.linalg.norm(
                row["clock0"] - amp * np.array([np.cos(angle), np.sin(angle)])
            )
            angle += 2 * np.arctan(val[O][0]) - np.pi / 2
        if name == "square":
            row["square"] = (
                obs[O].reshape(2, 8) @ ((np.eye(8)[0] - np.eye(8)[2]) / np.sqrt(2))
            ).tolist()
            row["spread_f"] = np.ptp([val[x][0] for x in sites])
            if n >= 2:
                row["two_step"] = (
                    np.linalg.norm(np.subtract(row["square"], rows[-2]["square"])) / amp
                )
                row["predicted"] = 2 * abs(
                    np.sin(np.arctan(rows[-1]["f0"]) - np.arctan(rows[-2]["f0"]))
                )
                require(
                    abs(row["two_step"] - row["predicted"]) < 1e-11, "reflection pair"
                )
        if n <= 7:
            row["open_f0"] = scalar[10, 10, 10, 0]
            row["open_f2"] = scalar[12, 10, 10, 0]
            row["open_error0"] = max(
                abs(row["open_f0"] - row["f0"]), abs(full[10, 10, 10] - obs[O]).max()
            )
            row["open_error2"] = max(
                abs(row["open_f2"] - row["f2"]),
                abs(full[12, 10, 10] - obs[SECOND]).max(),
            )
            if n <= 2:
                require(
                    max(row["open_error0"], row["open_error2"]) < 1e-12,
                    "pre-image cone",
                )
            *_, full, scalar = section(full, scalar)
        rows.append(row)
        if n == count:
            break
        wp, square, means, groups, nxt, fn = section(w, f)
        for t in range(1, 5):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            ref = zero.copy()
            if t <= 2:
                put(ref, g.bank[t], wp)
                put(ref, g.old + 2 * (t - 1), f)
                put(ref, g.avg if t == 1 else g.avg2, means)
                put(ref, g.sq if t == 1 else g.groups, square if t == 1 else groups)
            elif t == 3:
                put(ref, g.bank[3], wp * np.repeat([-1, 1], 8))
                put(ref, g.half, fn / 2)
                put(ref, g.y + 1, f)
                ref[..., g.y] = f[..., 0]
            else:
                put(ref, g.bank[0], nxt)
                put(ref, g.f, fn)
            errors[t - 1] = max(errors[t - 1], abs(raw - ref).max())
        w, f = nxt, fn
    print(name, errors, max(r.get("phase_error", 0) for r in rows), rows[-1]["f0"])
    require(
        max(errors) < 1e-11
        and max(abs(row["stock"] - budget) for row in rows) < 1e-12
        and max(abs(row["sum_f"] - 2 * budget * row["section"]) for row in rows)
        < 1e-10,
        "raw and section balances",
    )
    return {
        "name": name,
        "amp": amp,
        "phase": phase,
        "other": other,
        "wave": wave,
        "raw_max": errors.tolist(),
        "rows": rows,
    }


def main():
    g = Clock()
    step, graph = g.compile()
    print(graph["sha"], g.n)
    tests = [
        ("blank", 0),
        ("small", 0.01),
        ("large", 0.02),
        ("negative", -0.02),
        ("quadrature", 0.02, 1),
        ("two", 0.02, 0, 0.01),
        ("wave", 0.02, 0, 0, True),
        ("square", 0.01),
    ]
    runs = [trial(g, step, *args) for args in tests]
    write(
        "scalar_clock",
        {
            "graph": graph,
            "tests": runs,
            "scope": "Periodic 5-cube. Open probes through section 7 by 21-cube finite reach only. Fixed references and one occupied bank. Four native ticks per section. No raw stability or infinite time claim.",
        },
    )


if __name__ == "__main__":
    main()
