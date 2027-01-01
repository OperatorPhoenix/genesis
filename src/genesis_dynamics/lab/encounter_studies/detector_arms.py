"""Open finite cones for reflected detector arms. One complete ideal section per step."""

import numpy as np

from .audit import write
from .contender_compact import DIRS, SITES
from .triggerport import BAR, EDGES, TAU, I, J, P, U, V, require

COIN = np.full((8, 8), 0.25) - np.eye(8)
BASE = 16 / 11
GAIN = 16 / (BASE + 32 * U**2)
RHO = np.sqrt(TAU / GAIN)
Q = 0.001
AMP = 0.0001
ORIGIN = (0, 0, 0)


def walk(z, back=False):
    sites = list(z)
    a = np.zeros((len(z), 8, 8))
    a[:, I, J] = list(z.values())
    a[:, J, I] = -a[:, I, J]
    if not back:
        a = COIN @ a @ COIN
    b = {}
    for i, j in P:
        m, n = BAR[i], BAR[j]
        d = V[i] + V[j]
        for l in np.flatnonzero(a[:, i, j]):
            pos = tuple(sites[l] + d)
            if pos not in b:
                b[pos] = np.zeros((8, 8))
            b[pos][m, n] = a[l, i, j]
            b[pos][n, m] = -a[l, i, j]
    if not back:
        return {p: t[I, J] for p, t in b.items()}
    return {p: (COIN @ t @ COIN)[I, J] for p, t in b.items()}


def add(z, w, scalar=1):
    result = z.copy()
    for k, v in w.items():
        result[k] = result.get(k, 0) + scalar * v
    return result


def norm2(z):
    return sum(x @ x for x in z.values())


def arm(u):
    s = {(0, 0, 4): u}
    return add(walk(walk(s)), s, -1)


def reflect(z):
    swap = [0, 1, 2, 3, 5, 4, 6, 7]
    a, b = np.array(swap)[I], np.array(swap)[J]
    idx = [P.index(tuple(sorted(ij))) for ij in zip(a, b, strict=True)]
    return {(x, y, -l): v[idx] * np.sign(b - a) for (x, y, l), v in z.items()}


def rows():
    r = {ORIGIN: EDGES[0]}
    rec = []
    for n in range(1, 5):
        r = walk(r, True)
        rec.append(r.get((0, 0, 4), np.zeros(28)))
    row = rec[3] - rec[1]
    costs = np.array([norm2(arm(u)) for u in np.eye(28)])
    return row, costs


def turn(x):
    h = np.maximum(0, GAIN * x * x - TAU)
    y = h / (2 + 4 * h)
    return h, (1 - y * y) / (1 + y * y), 2 * y / (1 + y * y), (1 + y) / (1 - y)


def work(a, p, pp):
    # Secant integral. Evaluate kappa(x)-kappa(a) without cancelling unit terms.
    nodes, weights = np.polynomial.legendre.leggauss(8)
    r = p + (pp - p) * (nodes[:, None] + 1) / 2
    x = r
    for _ in range(8):
        x = r / turn(x)[3]
    ha = turn(a)[0]
    hx = turn(x)[0]
    diff = 4 * GAIN * (x + a) * (x - a) / ((2 + 3 * hx) * (2 + 3 * ha))
    return (pp - p) * (weights @ diff) / 4


def replay(z, sign):
    pstar = turn(Q / 2)[3] * Q / 2
    stock = 63 / 32 * Q**2 + 4 * pstar**2
    budget = norm2(z)
    results = []
    dp = np.zeros(4)
    for n in range(1, 9):
        w = walk(z)
        da = np.array(
            [
                EDGES[d] @ w.get(x, np.zeros(28))
                for x, d in zip(SITES, DIRS, strict=True)
            ]
        )
        p = pstar + dp
        a = da - Q / 2
        h, c, s, _ = turn(a)
        # Preserve exact dark fixed point if incident and stored errors vanish.
        ap = c * p + s * a
        pp = s * p - c * a
        dark = (da == 0) & (dp == 0)
        dj = ap - a - Q
        dj[dark] = 0
        dp = pp - pstar
        dp[dark] = 0
        dA = work(a, p, pp)
        dA[dark] = 0
        z = add(w, {x: j * EDGES[d] for x, d, j in zip(SITES, DIRS, dj, strict=True)})
        results.append(
            {
                "n": n,
                "incident_delta": da.tolist(),
                "h": h.tolist(),
                "j_delta": dj.tolist(),
                "stored_delta": dp.tolist(),
                "local_dA": dA.tolist(),
                "sum_dA": dA.sum(),
                "relative_norm": np.sqrt(norm2(z) + dp @ dp),
            }
        )
    return {
        "sign": sign,
        "background_stock": stock,
        "pulse_stock": budget,
        "combined_norm": np.sqrt(stock + budget),
        "frames": results,
        "work": sum(r["sum_dA"] for r in results),
    }


def main():
    row, costs = rows()
    label = int(np.argmax(abs(row) / np.sqrt(costs)))
    z = arm(np.eye(28)[label])
    scale = AMP / np.sqrt(2 * norm2(z))
    arms = {k: v * scale for k, v in z.items()}
    runs = [replay(add(arms, reflect(arms), s), s) for s in [1, -1]]
    price = 0.044 * 1.000163**2 * 1940 / 0.58**2
    radius = AMP * np.sqrt((1 + 2 * Q * price) / (1 - 0.022 * Q))
    floor = Q / 2 - radius
    write(
        "detector_arms",
        {
            "label": label,
            "pair": P[label],
            "row": row.tolist(),
            "costs": costs.tolist(),
            "scale": scale,
            "positive_arm": [[list(p), v.tolist()] for p, v in sorted(arms.items())],
            "price": price,
            "radius": radius,
            "margin": floor - RHO,
            "runs": runs,
            "scope": "Reduced finite open cone, subtract compact J=.001 square stationary background. Section n observes after nth free Z. Eight-point quadrature for local work. Not raw CSR or a direct late measurement.",
        },
    )
    for r in runs:
        print(r["sign"], r["combined_norm"], r["frames"][1], r["work"], flush=True)
    print("margin", floor - RHO)
    require(
        label == 25 and all(r["combined_norm"] < 0.0025 for r in runs) and floor > RHO,
        "guard",
    )
    require(
        runs[0]["frames"][1]["sum_dA"] < 0 and abs(runs[1]["work"]) < 1e-29, "parity"
    )


if __name__ == "__main__":
    main()
