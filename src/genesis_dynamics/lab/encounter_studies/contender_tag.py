"""Read a hidden stationary contrast by changing only launch pair means."""

import itertools
from hashlib import sha256

import numpy as np

from .audit import OUT
from .contender import BASE, H, circuit, init, peak
from .triggerport import (
    EDGES,
    SH,
    TAU,
    P,
    U,
    contrast,
    exterior,
    inverse,
    require,
    write,
)

SITE = (1, 1, 0)
D = 1
PAIR = P.index((1, 3))
BIAS = 0.00033090
AMP = 0.0005


def impulse():
    G = np.zeros((*SH, 28))
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        for x in itertools.product(range(2), repeat=3):
            a, b = 2 * j + x[j], 2 * k + x[k]
            G[(*x, P.index(tuple(sorted((a, b)))))] += (-1) ** sum(x) * (
                0.5 if a < b else -0.5
            )
    require(peak(exterior(G) - G) < 1e-14 and peak(G @ EDGES.T) == 0, "density impulse")
    return G


def prediction(delta, s, b):
    e = U + TAU
    gain = 1 / (1 + 14 * delta / 4)
    m1 = e * (gain - 1)
    w = s * AMP * impulse()[SITE] + b * EDGES[D]
    w[PAIR] *= gain
    q = b * (1 - (1 - gain) / 16) + s * AMP * (1 - gain) / 8
    require(abs(q - w @ EDGES[D]) < 1e-17, "sign convention")
    g2 = 1 / (1 + abs(EDGES[:, PAIR]) * m1)
    g3 = 1 / (1 + e * (g2 - 1))
    g4 = 1 / (1 + e * (g3 - 1))
    a2 = g2 * (EDGES @ w)
    a4 = a2[D] * g3[D] * g4[D]
    den = BASE + 16 * (U**2 + (U + e * (g4[D] - 1)) ** 2)
    pre = 16 * a4**2 / den - TAU
    h = max(0, pre)
    y = 4 * h / (8 + 16 * h)

    # Relative denominator excess propagates separately in direct and turn branches.
    def copy(m):
        return e * (1 / (1 + m) - 1)

    m = e * (g4[D] - 1)
    a = a4
    for _ in range(2):
        a /= 1 + m
        m = copy(m)
    a7 = a / (1 + m)
    ma7 = copy(m)
    pout = -a * (1 - y * y) / (1 + y * y) / (1 + m)
    maout = copy(2 * U * m / (1 + y * y))
    aout = 2 * y * a / (1 + y * y) / (1 + 2 * U * m / (1 + y * y))
    j = (aout - a7) / (1 + maout + ma7)
    k = pout / (1 + ma7)
    mk = copy(ma7)
    k /= 1 + mk
    # Pair (1,3) perturbs one k mean in EACH triple, even at the masked direction.
    p10_scout = k / (1 + copy(mk))
    p10 = k / (1 + 2 * copy(mk))
    return {
        "gains": [gain, g2[D], g3[D], g4[D]],
        "denominators": [8 / gain, 8 / g2[D], 8 * H / g3[D], 8 / g4[D], den],
        "q": q,
        "a2": a2.tolist(),
        "a4": a4,
        "pre": pre,
        "h": h,
        "y": y,
        "j": j,
        "p10": p10,
        "p10_scout": p10_scout,
    }


def run(g, step, X, s, b, delta, G, incoming):
    z = s * AMP * G + b * incoming
    raw = init(g, X, np.concatenate((z, np.zeros((*SH, 1))), axis=-1))
    base = g.banks[0]
    raw[0, 0, 0, base : base + 56] += delta
    pred = prediction(delta, s, b)
    rec = {
        "sign": s,
        "b": b,
        "delta": delta,
        "pred": pred,
        "budget": (z * z).sum(),
        "fires": [],
    }
    for t in range(1, 11):
        raw = step.step(raw.ravel()).reshape(raw.shape)
        hs = raw[..., g.h : g.h + 6]
        rec["fires"].extend([[t, *ix, hs[tuple(ix)]] for ix in np.argwhere(hs > 0)])
        cell = raw[SITE]
        if t == 1:
            w = contrast(cell, g.banks[1], 28)
            rec["q"] = w @ EDGES[D]
            rec["w"] = w.tolist()
        elif t == 2:
            rec["a2"] = contrast(cell, g.gated[3] - 12, 6).tolist()
        elif t == 4:
            rec["a4"] = contrast(cell, g.gated[4], 12)[2 * D]
        elif t == 5:
            rec["h"] = cell[g.h + D]
        elif t == 6:
            rec["y"] = cell[g.y + 3 * D]
        elif t == 8:
            rec["j"] = contrast(cell, g.gate, 12)[2 * D]
    zp = contrast(raw, base, 29)
    rec["p10"] = zp[SITE][-1]
    rec["z10"] = zp[SITE][:-1].tolist()
    rec["electric10"] = (EDGES @ zp[SITE][:-1]).tolist()
    rec["error"] = {
        k: peak(np.asarray(rec[k]) - pred[k])
        for k in ("q", "a2", "a4", "h", "y", "j", "p10")
    }
    print(delta, s, b, rec["h"], rec["j"], rec["p10"], rec["error"], flush=True)
    return rec, zp


def main():
    g = circuit()
    step, data = g.compile()
    require(
        data["sha"]
        == "b535aec98b567841e597b2e4e34bb9a165f5e52c490e20b0819d43e67f74d994",
        "same graph",
    )
    mask = np.full(SH, 6)
    mask[SITE] = D
    X = np.repeat((mask[..., None] == np.arange(7))[..., None], 8, axis=-1) * H
    G = impulse()
    w = np.zeros_like(G)
    w[SITE] = EDGES[D]
    incoming = inverse(w)
    require(
        peak(exterior(incoming) - w) < 1e-14 and abs(np.sum(G * incoming)) < 1e-14,
        "orthogonal",
    )
    runs = []
    saved = {"G": G, "incoming": incoming, "mask": mask}
    comparisons = []
    for label, delta in (("normal", 0), ("tag", 0.01)):
        for name, b in (("bias", BIAS), ("alone", 0)):
            outputs = []
            for s in (1, -1, 0):
                r, out = run(g, step, X, s, b, delta, G, incoming)
                runs.append(r)
                outputs.append(out)
                saved[label + name + str(s)] = out
            diff = outputs[0] - outputs[1]
            comparisons.append(
                {
                    "delta": delta,
                    "b": b,
                    "delta_j": runs[-3]["j"] - runs[-2]["j"],
                    "delta_h": runs[-3]["h"] - runs[-2]["h"],
                    "delta_p10": diff[SITE][-1],
                    "delta_electric10": (EDGES @ diff[SITE][:-1]).tolist(),
                    "field_after_subtracting_hidden": peak(
                        diff[..., :28] - 2 * AMP * G
                    ),
                    "global_electric": peak(diff[..., :28] @ EDGES.T),
                    "initial_budget_gap": runs[-3]["budget"] - runs[-2]["budget"],
                }
            )
    path = OUT / "contender_tag.npz"
    np.savez_compressed(path, **saved)
    write(
        "contender_tag",
        dict(
            **data,
            shape=SH,
            site=SITE,
            direction=D,
            amp=AMP,
            raw=path.name,
            sha256=sha256(path.read_bytes()).hexdigest(),
            runs=runs,
            comparisons=comparisons,
            scope="Origin bank-zero 28 field pair means tagged. q is selected incident projection before projection-row rescaling. Electric10 is six edge projections. Output archives store 29 bank-zero contrasts per site. Full fields already differ by hidden input.",
        ),
    )
    for r in runs:
        require(max(r["error"].values()) < 1e-13, "transfer")
        require(len(r["fires"]) == int(r["pred"]["h"] > 0), "fires")


if __name__ == "__main__":
    main()
