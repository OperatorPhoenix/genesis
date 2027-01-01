"""Autonomous seven-way competition on the ten-tick square trigger wiring."""

import numpy as np

from .triggerport import (
    EDGES,
    SH,
    TAU,
    R,
    U,
    V,
    build,
    contrast,
    exterior,
    require,
    write,
)

BASE = 16 / 11
PROPOSED = (1 - TAU + np.sqrt((1 + TAU) ** 2 - 4 * BASE / 64)) / 2


def scalar(x):
    return 64 * x * x / (BASE + 64 * x * x) - TAU


H = PROPOSED
for _ in range(32):
    H = scalar(H)
W = (8 - BASE / H - 32 * U) / 32
RW = (W + TAU) / 3


def circuit():
    g = build()
    skip = set(range(g.flags, g.flags + 12)) | set(range(g.gated[3], g.gated[5]))
    g.terms = [t for t in g.terms if t.dst_species not in skip]
    g.x = np.r_[g.flags : g.flags + 12, g.n : g.n + 44].reshape(7, 8)
    g.take(44)
    g.high = g.take(8)
    g.aux = g.take(6)
    for d, row in enumerate(g.x):
        for dst in row:
            for i, src in enumerate(g.x):
                for j in src:
                    g.tap(dst, 8, (j, j), int(d == i))
    for dst in range(g.high, g.high + 8):
        for j in range(g.high, g.high + 8):
            g.tap(dst, 8, (j, j))
    for i in range(6):
        dst = g.aux + i
        for j, w in enumerate((8, 4, 4 * (-1) ** i)):
            for side in (0, 1):
                g.tap(dst, w * (-1) ** side, (g.aux + 2 * j + side, g.high))
        g.fill_product(dst, 32, (g.high,))
    projection = g.gated[3] - 12
    for d in range(6):
        for l, src in enumerate((projection + 2 * d, g.banks[2] + 56)):
            pos = 4 * d + 2 * l
            for rail in (0, 1):
                dst = g.gated[3] + pos + rail
                for side in (0, 1):
                    for j, w in enumerate((8, 4)):
                        g.tap(dst, w * (-1) ** side, (g.ref + 2 * j + side, g.high))
                    for i in range(7):
                        g.tap(
                            dst,
                            4,
                            (src + side, g.x[i, 0]),
                            int(i == d) * (-1) ** (side + rail),
                        )
                    for j in range(4):
                        g.tap(dst, 4, (g.aux + 2 * (j % 3) + side, g.high + j // 3), 0)
            g.copy(g.gated[4] + pos, g.gated[3] + pos)
    return g


def peak(x):
    return float(np.max(np.abs(x)))


def loops(mask):
    seen = set()
    cycles = []
    for start in np.ndindex(SH):
        path = []
        x = start
        while x not in seen and 0 <= mask[x] < 6:
            seen.add(x)
            path.append(x)
            x = tuple((x + V[mask[x]]) % SH)
        if x in path:
            cycles.append(path[path.index(x) :])
    return cycles


def ideal(zp, mask):
    w = exterior(zp[..., :28])
    p = zp[..., 28:]
    sel = mask[..., None] == np.arange(6)
    a = sel * (w @ EDGES.T)
    h = np.maximum(0, 16 * a * a / (BASE + 32 * U**2) - TAU)
    y = 4 * h / (8 + 16 * h)
    c = (1 - y * y) / (1 + y * y)
    s = 2 * y / (1 + y * y)
    return np.concatenate(
        (
            w + ((s - 1) * a + c * sel * p) @ EDGES,
            ((1 + s) * sel * p - c * a).sum(-1, keepdims=True) - p,
        ),
        axis=-1,
    )


def init(g, X, zp):
    raw = np.full((*SH, g.n), U)
    raw[..., g.ref : g.ref + 8] += R * np.array([1, -1] * 4)
    raw[..., g.x] = X
    raw[..., g.high : g.high + 8] = H
    raw[..., g.aux :] = W + RW * np.array([1, -1] * 3)
    raw[..., g.h : g.h + 6] = 0
    raw[..., g.y : g.y + 18 : 3] = 0
    b = g.banks[0]
    raw[..., b : b + 58 : 2] += zp
    raw[..., b + 1 : b + 58 : 2] -= zp
    return raw


def run(g, step, kind, X, zp, ticks, noise=0):
    raw = init(g, X, zp)
    if noise:
        raw += np.random.default_rng(827).uniform(-noise, noise, raw.shape)
        X = raw[..., g.x].copy()
    scores = (X**2).mean(-1)
    order = np.argsort(-scores, axis=-1, kind="stable")
    mask = order[..., 0].copy()
    if kind == "cold":
        mask.fill(-1)
    target = H * (mask[..., None] == np.arange(7))
    b = g.banks[0]
    pairs = np.r_[b : g.h : 2, g.y + 1 : g.y + 18 : 3, g.turn : g.x[1, 4] : 2]
    report = []
    section = []
    pred = None
    winner = mask.copy()
    for t in range(ticks + 1):
        actual = raw[..., g.x]
        amp = actual[..., 0]
        live = (amp > 0).sum(-1)
        winner = amp.argmax(-1)
        winner[live != 1] = -1
        means = (raw[..., pairs] + raw[..., pairs + 1]) / 2
        refs = raw[..., :8]
        aux = raw[..., g.aux :]
        rec = {
            "t": t,
            "contender_error": peak(actual - X),
            "unresolved": int((live > 1).sum()),
            "dead": int((live == 0).sum()),
            "selector_error": peak(amp - target),
            "means": peak(means - U),
            "high": peak(raw[..., g.high : g.high + 8] - H),
            "fill": peak(raw[..., g.fill : g.flags] - U),
            "U": peak((refs[..., ::2] + refs[..., 1::2]) / 2 - U),
            "r": peak(contrast(raw, 0, 4) - R),
            "W": peak((aux[..., ::2] + aux[..., 1::2]) / 2 - W),
            "rW": peak(contrast(raw, g.aux, 3) - RW),
            "values": [raw.min(), raw.max()],
        }
        report.append(rec)
        if t % 10 == 0:
            signal = contrast(raw, b, 29)
            section.append(
                {
                    "t": t,
                    "norm": np.linalg.norm(signal),
                    "error": None if pred is None else peak(signal - pred),
                    "section_mean": peak(means[..., :29] - U),
                    "raw_norm": np.linalg.norm(raw),
                }
            )
            pred = ideal(signal, mask)
        if t == ticks:
            break
        loads = 64 * (X**2).mean(-1)
        X = np.maximum(0, loads / (BASE + loads.sum(-1, keepdims=True)) - TAU)[
            ..., None
        ]
        src = np.stack(
            [
                raw[..., s : s + 2]
                for d in range(6)
                for s in (g.gated[3] - 12 + 2 * d, g.banks[2] + 56)
            ],
            axis=-2,
        )
        den = (
            BASE
            + (refs[..., :4] * [8, 8, 4, 4]).sum(-1) * raw[..., g.high]
            + 4
            * (
                (aux.sum(-1) * raw[..., g.high])
                + aux[..., :2].sum(-1) * raw[..., g.high + 1]
            )
        )
        den = den[..., None] + 4 * src.sum(-1) * amp.sum(-1, keepdims=True)
        expected = (
            4 * (src[..., 0] - src[..., 1]) * np.repeat(amp[..., :6], 2, axis=-1) / den
        )
        raw = step.step(raw.ravel()).reshape(raw.shape)
        rec["gate_error"] = peak(contrast(raw, g.gated[3], 12) - expected)
    print(
        kind,
        g.n,
        np.unique(winner, return_counts=True),
        [len(c) for c in loops(winner)],
        max(x["means"] for x in report),
        section[-1],
        flush=True,
    )
    return {
        "kind": kind,
        "noise": noise,
        "score": scores.tolist(),
        "first_two": order[..., :2].tolist(),
        "expected": mask.tolist(),
        "resolved": winner.tolist(),
        "loops": loops(winner),
        "history": report,
        "section": section,
    }


def main():
    g = circuit()
    print(g.n, len(g.terms), H, W, flush=True)
    step, data = g.compile()
    rng = np.random.default_rng(7791)
    X = rng.uniform(0.1, 1, (*SH, 7, 8))
    zp = rng.standard_normal((*SH, 29))
    zp *= 0.0025 / np.linalg.norm(zp)
    win = np.argmax((X**2).sum(-1), axis=-1)
    fixed = H * np.broadcast_to((win[..., None] == np.arange(7))[..., None], X.shape)
    idle = np.zeros_like(X)
    idle[..., 6, :] = H
    cases = [
        ("iid", X, 100, 0),
        ("perturbed", X, 100, 1e-7),
        ("fixed", fixed, 30, 0),
        ("idle", idle, 20, 0),
        ("cold", idle * 0 + 0.001, 20, 0),
        ("tie", idle * 0 + 0.6, 30, 0),
    ]
    runs = [run(g, step, k, x, zp, t, n) for k, x, t, n in cases]
    write(
        "contender",
        dict(
            **data,
            shape=SH,
            U=U,
            W=W,
            R=R,
            RW=RW,
            H=H,
            proposed=PROPOSED,
            residual=scalar(PROPOSED) - PROPOSED,
            seed=7791,
            noise_seed=827,
            initial_X=X.tolist(),
            initial_zp=zp.tolist(),
            runs=runs,
            scope="5-cube, independent 56 draws per site. Noise additive uniform in all raw coordinates. Resolved -1 means absent or multiple. Tied first argmax is only a comparison. Section error against one ideal step from actual preceding signal with predicted mask.",
        ),
    )
    for case in runs:
        require(
            max(
                max(r["contender_error"], r.get("gate_error", 0))
                for r in case["history"]
            )
            < 1e-11,
            "competition",
        )
        if case["kind"] != "tie":
            require(case["resolved"] == case["expected"], "mask")


if __name__ == "__main__":
    main()
