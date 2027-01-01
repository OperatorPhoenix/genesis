"""Five-cube nonlinear exchange test. Only the initial rails and masks are supplied."""

import numpy as np

from .flag_selector import (
    BAR,
    EDGES,
    SH,
    C,
    O,
    P,
    V,
    exterior,
    law,
    read,
    require,
    write,
)
from .mobile_marker import E, I, J

U = 6 / 55
TAU = 2.0**-20
R = (U + TAU) / 3


class Rows:
    def __init__(self):
        self.n = 0
        self.terms = []
        self.ref = self.take(8)
        self.fill = self.take(12)
        self.flags = self.take(12)
        for dest in range(self.fill, self.fill + 12):
            self.baseline(dest)
            self.shunt(dest, 36)
        for rail in range(2):
            for dest in range(self.ref + rail, self.ref + 8, 2):
                self.baseline(dest)
                self.linear(dest, self.ref + 4, 4 * (-1) ** rail)
                self.shunt(dest, 28)
        for j in range(6):
            self.copy(self.flags + 2 * j, self.flags + 2 * j)

    def take(self, n=1):
        i = self.n
        self.n += n
        return i

    def pairs(self, n):
        return self.take(n * 2)

    def tap(self, dest, m, src, sign=None, off=O):
        require(1 <= abs(m) <= 8, "weight")
        self.terms.append(
            law.StencilTerm(
                int(np.sign(m)) if sign is None else sign,
                abs(int(m)),
                (off,) + (O,) * (len(src) - 1),
                int(dest),
                tuple(map(int, src)),
            )
        )

    def linear(self, dest, src, w, off=O):
        self.tap(dest, w, (src,), off=off)
        self.tap(dest, -w, (src + 1,), off=off)

    def baseline(self, dest):
        self.linear(dest, self.ref, 8)
        self.linear(dest, self.ref + 2, 4)

    def shunt(self, dest, w, w2=0):
        for count, degree in ((w, 1), (w2, 2)):
            require(0 <= count <= 96, "shunt")
            for i in range(0, count, 8):
                self.tap(dest, min(count - i, 8), (self.fill + i // 8,) * degree, 0)

    def ordinary(self, dst, taps):
        for rail in range(2):
            dest = dst + rail
            self.baseline(dest)
            for src, w, *rest in taps:
                self.linear(dest, src, w * (-1) ** rail, *rest)
            self.shunt(dest, 36 - 2 * sum(abs(t[1]) for t in taps))

    def copy(self, dst, src, w=4):
        self.ordinary(dst, [(src, w)])

    def select(self, dst, src, d):
        for rail in range(2):
            dest = dst + rail
            self.baseline(dest)
            self.linear(dest, src, (-1) ** rail)
            for i in range(2):
                for j in range(2):
                    self.tap(
                        dest,
                        8 * (-1) ** (i + j + rail),
                        (src + i, self.flags + 2 * d + j),
                    )
            self.shunt(dest, 28, 23)

    def free(self, dst, src):
        for i, j in P:
            a, b = BAR[i], BAR[j]
            out = dst + 2 * P.index(tuple(sorted((a, b))))
            off = tuple(map(int, -V[i] - V[j]))
            taps = []
            for k, (m, n) in enumerate(P):
                det = int(C[i, m] * C[j, n] - C[i, n] * C[j, m])
                if det:
                    taps.append((src + 2 * k, det // 4 * (1 if a < b else -1), off))
            self.ordinary(out, taps)

    def compile(self):
        spec = law.HomogeneousLatticeSpec(
            shape=SH,
            terms=tuple(self.terms),
            config=law.ArcheConfig.relaxed(n_species=self.n),
            n_species=self.n,
            name="triggerport",
        )
        csr = spec.compile()
        audit = law.ConstraintAuditor.audit(
            csr, spec=spec, strict=True, u_schedule=[None, None]
        )
        require(audit["passed"], "native audit")
        return law.FastCSRStepperF64(csr), {
            "sha": csr.csr_sha256,
            "audit": audit,
            "terms": len(self.terms),
            "species": self.n,
        }

    def launch(self, mask):
        raw = np.full((*SH, self.n), U)
        raw[..., self.ref : self.ref + 8] += R * np.array([1, -1] * 4)
        raw[..., self.flags : self.flags + 12] += (
            np.where(mask[..., None] == np.repeat(np.arange(6), 2), 1, -1)
            * np.array([1, -1] * 6)
            / 16
        )
        return raw

    def trigger(self, dst, src):
        self.tap(dst, 4, (src, src))
        self.tap(dst, 4, (src + 1, src + 1))
        self.tap(dst, -8, (src, src + 1))
        self.shunt(dst, 0, 16)  # signed squares and cross product load 16U²

    def fill_product(self, dest, size, factors):
        for i in range(0, size, 8):
            self.tap(dest, min(8, size - i), (self.fill + i // 8, *factors), 0)

    def turn_control(self, dst, h):
        for t in range(3):
            dest = dst + t
            for side, w in enumerate((8, -16) if t == 0 else (12, -12)):
                for mul, rest in ((1, ()), (2, (h,))):
                    for i in range(0, mul * abs(w), 8):
                        self.tap(
                            dest,
                            int(np.sign(w)) * min(8, mul * abs(w) - i),
                            (self.ref + side + 2 * (i // 8), *rest),
                        )
            self.tap(dest, -4 if t == 2 else 4, (h,))
            # Unpaired numerator has asymmetric reference loads: replace
            # 8U and 16Uh by positive reference shunts to restore 8+16h.
            if t == 0:
                self.tap(dest, 8, (self.ref + 2,), 0)
                for i in (4, 6):
                    self.tap(dest, 8, (self.ref + i, h), 0)
                self.shunt(dest, 28)
                self.fill_product(dest, 46, (h,))
            else:
                self.shunt(dest, 36)
                self.fill_product(dest, 62, (h,))

    def rotate(self, dst, x, v, y, sign):
        for rail in (0, 1):
            dest = dst + rail
            s = (-1) ** rail
            self.baseline(dest)
            self.linear(dest, x, 4 * s * sign)
            for i in range(2):
                for j in range(2):
                    self.tap(dest, 4 * s * (-1) ** (i + j), (v + i, y + 1 + j))
            self.shunt(dest, 22, 39)
            for i in range(2):
                for src, w in [(self.ref, 8), (self.ref + 2, 4), (x, -4 * s * sign)]:
                    self.tap(dest, w * (-1) ** i, (src + i, y, y))
            self.fill_product(dest, 23, (y, y))
            self.tap(dest, 2, (y, y), 0)


def build():
    g = Rows()
    banks = [g.pairs(29) for _ in range(10)]
    g.free(banks[1], banks[0])
    for t in range(1, 10):
        g.copy(banks[t] + 56, banks[t - 1] + 56)
        if t not in (1, 9):
            for j in range(28):
                g.copy(banks[t] + 2 * j, banks[t - 1] + 2 * j)
    projection = g.pairs(6)
    gated = {t: g.pairs(12) for t in range(3, 8)}
    h = g.take(6)
    y = g.take(18)
    turn = g.pairs(12)
    gate = g.pairs(12)
    sums = g.pairs(2)
    for d, edge in enumerate(EDGES):
        g.ordinary(
            projection + 2 * d,
            [(banks[1] + 2 * i, int(4 * v)) for i, v in enumerate(edge) if v],
        )
        for i, src in enumerate([projection + 2 * d, banks[2] + 56]):
            pos = 4 * d + 2 * i
            g.select(gated[3] + pos, src, d)
            for t in range(4, 8):
                g.copy(gated[t] + pos, gated[t - 1] + pos, 8 if t == 4 else 4)
        a = gated[6] + 4 * d
        g.trigger(h + d, gated[4] + 4 * d)
        g.turn_control(y + 3 * d, h + d)
        g.rotate(turn + 4 * d, a + 2, a, y + 3 * d, 1)
        g.rotate(turn + 4 * d + 2, a, a + 2, y + 3 * d, -1)
        for i in range(2):
            pos = 4 * d + 2 * i
            g.ordinary(gate + pos, [(turn + pos, 4), (gated[7] + pos, 4 if i else -4)])
    for i in range(28):
        g.ordinary(
            banks[9] + 2 * i,
            [(banks[8] + 2 * i, 4)]
            + [
                (gate + 4 * d, int(4 * edge[i]))
                for d, edge in enumerate(EDGES)
                if edge[i]
            ],
        )
        g.copy(banks[0] + 2 * i, banks[9] + 2 * i)
    for group in range(2):
        g.ordinary(
            sums + 2 * group,
            [(gate + 4 * d + 2, 4) for d in range(3 * group, 3 * group + 3)],
        )
    g.ordinary(banks[0] + 56, [(sums, 4), (sums + 2, 4), (banks[9] + 56, -4)])
    g.banks = banks
    g.h = h
    g.y = y
    g.turn = turn
    g.gate = gate
    g.gated = gated
    return g


def inverse(w):
    arr = np.zeros((*SH, 8, 8))
    for t, (i, j) in enumerate(P):
        a, b = BAR[i], BAR[j]
        arr[..., a, b] = np.roll(w[..., t], -V[a] - V[b], (0, 1, 2))
        arr[..., b, a] = -arr[..., a, b]
    coin = 2 * np.outer(E, E) - np.eye(8)
    return (coin @ arr @ coin)[..., I, J]


def contrast(raw, idx, count):
    return (
        raw[..., idx : idx + 2 * count : 2] - raw[..., idx + 1 : idx + 2 * count : 2]
    ) / 2


def trial(g, step, mask, amp, port, kind, sections=4):
    w = np.zeros((*SH, 28))
    w[O] = amp * EDGES[0]
    z = inverse(w)
    require(abs(exterior(z) - w).max() < 1e-16, "inverse")
    if kind == "near":
        z.fill(0)
        z[2, 0, 0] = amp * EDGES[0]
    p = np.zeros(SH)
    p[O] = port
    budget = (z * z).sum() + (p * p).sum()
    active = mask[..., None] == np.arange(6)
    raw = g.launch(mask)
    raw[..., g.h : g.h + 6] = 0
    raw[..., g.y : g.y + 18 : 3] = 0
    fixed = raw[..., : g.banks[0]].copy()
    start = g.banks[0]
    raw[..., start : start + 56 : 2] += z
    raw[..., start + 1 : start + 56 : 2] -= z
    raw[..., start + 56] += p
    raw[..., start + 57] -= p
    expected = read(z)
    records = []
    for t in range(sections + 1):
        field = contrast(raw, start, 28)
        store = contrast(raw, start + 56, 1)[..., 0]
        q = read(field)
        errors = {
            "z": abs(field - z).max(),
            "p": abs(store - p).max(),
            "q": abs(q - read(z)).max(),
            "balance": abs(expected - q).max(),
            "stock": abs((field * field).sum() + (store * store).sum() - budget),
            "idle": abs(raw[..., g.banks[1] : g.h] - U).max(),
        }
        rec = {
            "t": t * 10,
            "z": field.tolist(),
            "p": store.tolist(),
            "q": q.tolist(),
            "errors": errors,
        }
        records.append(rec)
        if t == sections:
            break
        w = exterior(z)
        a = active * (w @ EDGES.T)
        masked = active * p[..., None]
        h = np.maximum(0, 16 * a * a / (16 / 11 + 32 * U * U) - TAU)
        y = 4 * h / (8 + 16 * h)
        c = (1 - y * y) / (1 + y * y)
        s = 2 * y / (1 + y * y)
        ap = c * masked + s * a
        pp = s * masked - c * a
        j = ap - a
        k = pp + masked
        z = w + j @ EDGES
        p = k.sum(-1) - p
        rec["active"] = []
        for phase in range(1, 11):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            errors["control"] = max(
                errors.get("control", 0), abs(raw[..., :start] - fixed).max()
            )
            if phase == 4:
                actual = contrast(raw, g.gated[4], 12)
                errors["masked"] = max(
                    abs(actual[..., ::2] - a).max(),
                    abs(actual[..., 1::2] - masked).max(),
                )
            if phase == 5:
                hs = raw[..., g.h : g.h + 6]
                errors["h"] = abs(hs - h).max()
                rec["fires"] = [
                    list(map(int, x)) + [float(hs[tuple(x)])]
                    for x in np.argwhere(hs > 0)
                ]
            if phase == 6:
                ys = raw[..., g.y : g.y + 18 : 3]
                errors["y"] = abs(ys - y).max()
            if phase == 7:
                turn = contrast(raw, g.turn, 12)
                errors["turn"] = max(
                    abs(turn[..., ::2] - ap).max(), abs(turn[..., 1::2] - pp).max()
                )
                for pos in np.argwhere(active):
                    i = tuple(pos)
                    rec["active"].append(
                        {
                            "index": list(map(int, pos)),
                            "a": a[i],
                            "p": masked[i],
                            "h": hs[i],
                            "y": ys[i],
                            "new_a": turn[..., ::2][i],
                            "new_p": turn[..., 1::2][i],
                            "shift_a": turn[..., ::2][i] - masked[i],
                            "shift_p": turn[..., 1::2][i] + a[i],
                        }
                    )
            if phase == 8:
                jk = contrast(raw, g.gate, 12)
                errors["gate"] = max(
                    abs(jk[..., ::2] - j).max(), abs(jk[..., 1::2] - k).max()
                )
                for d in range(6):
                    src = jk[..., 2 * d]
                    expected += (np.roll(src, V[d], (0, 1, 2)) - src) / 2
    peak = max(max(r["errors"].values()) for r in records)
    print(kind, amp, port, peak, [len(r["fires"]) for r in records[:-1]], flush=True)
    if peak >= 1e-12:
        print([r["errors"] for r in records])
    require(peak < 1e-12, "trigger section")
    return {
        "records": records,
        "kind": kind,
        "amp": amp,
        "initial_p": port,
        "mask": mask.tolist(),
        "budget": budget,
    }


def panel(g, step, data):
    masks = {}
    for name, dirs in [
        ("off", ()),
        ("single", (0,)),
        ("square", (0, 2, 1, 3)),
        ("reverse", (2, 0, 3, 1)),
    ]:
        mask = np.full(SH, -1)
        site = np.zeros(3, dtype=int)
        for d in dirs:
            mask[tuple(site)] = d
            site += V[d]
        masks[name] = mask
    runs = {}
    for name, mask in masks.items():
        for label, amp in (("low", 0.00025), ("high", 0.0005)):
            runs[name + "_" + label] = trial(g, step, mask, amp, 0.0, "focus")
    for sign in (-1, 1):
        runs["mixed" + str(sign)] = trial(
            g, step, masks["square"], 0.0005, sign * 0.0002, "focus"
        )
        runs["near" + str(sign)] = trial(
            g, step, masks["square"], sign * 0.005, 0.0, "near"
        )
    runs["blank"] = trial(g, step, masks["square"], 0.0, 0.0, "focus")
    write(
        "triggerport",
        dict(
            **data,
            u=U,
            r=R,
            tau=TAU,
            shape=SH,
            runs=runs,
            scope="Native ten-step sections. Unscaled contrasts. Trigger t+5, y t+6, rotation t+7, gate t+8. Mask −1 inactive. Focus inverse Z of amp ell+x at origin. Near starts ell+x two sites along x. No infinite-limit claim.",
        ),
    )


def main():
    g = build()
    print(g.n, len(g.terms), flush=True)
    step, data = g.compile()
    print(data, flush=True)
    panel(g, step, data)


if __name__ == "__main__":
    main()
