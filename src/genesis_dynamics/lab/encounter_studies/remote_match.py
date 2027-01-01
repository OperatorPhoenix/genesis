"""Finite remote phase tests. Compare differences before summing over unchanged core."""

import numpy as np
from scipy.sparse import csc_matrix, eye
from scipy.sparse.linalg import splu

from .gap_mode import require, rule, source, wave, write
from .gap_release import start
from .plane import OUT
from .source_response import derivative


def refine(n):
    _, jac = derivative(n)
    with np.load(OUT / f"remote_{n}.npz") as arc:
        L, lam = arc["L"], arc["lam"]
    M = csc_matrix(jac.T)
    for k, t in enumerate(lam):
        v = L[:, k].copy()
        lu = splu(M - (t + 1e-8) * eye(5 * n, format="csc"))
        for _ in range(4):
            v = lu.solve(v)
            v *= np.linalg.norm(L[:, k]) / np.linalg.norm(v)
        require(np.linalg.norm(v - L[:, k]) < 1e-6 * np.linalg.norm(v), "orientation")
        L[:, k] = v
    return L, lam


def contrasts(p, m, base):
    j = np.arange(len(p)) - len(p) // 2
    dp = (p - m) * (p + m)
    moments = []
    for lag in range(-2, 3):
        u = np.roll(p, -lag, axis=0)
        v = np.roll(m, -lag, axis=0)
        for power in (0, 1):
            weight = (j**power)[:, None]
            moments.append(((p - m) * weight).T @ u + (m * weight).T @ (u - v))
    return {
        "site": abs(dp.sum(1)).max(),
        "budget": max(
            abs(((z - base) * (z + base)).reshape(-1, 2, 2).sum((0, 2))).max()
            for z in (p, m)
        ),
        "moment": np.abs(moments).max(),
    }


def native(st, base, z, guard):
    q = base.copy()
    r = (q[guard, 0] - q[guard, 1]) / 2
    u = (q[guard, 0] + q[guard, 1]) / 2
    for axis in (0, 1):
        q[guard, 4 + 2 * axis] = u + r * z[guard, axis]
        q[guard, 5 + 2 * axis] = u - r * z[guard, axis]
    initial = wave(q[:, :8]).T
    for _ in range(8):
        old = (q[:, 0] - q[:, 1]) / 2
        q = st.step(q.ravel()).reshape(q.shape)
        require(q[:, :22].min() > 0, "active")
    return initial, np.vstack((-wave(q[:, :8]), (q[:, 0] - q[:, 1]) / 2, q[:, 22], old))


def evaluate(n, side, L, lam):
    dual = L.reshape(5, n, 2)[:2]
    z = np.zeros((n, 2))
    o = n // 2
    z[o - 64 : o + 64] = source()[0, :, 2:]
    angles = []
    for d in range(20, 28):
        idx = o + side * np.arange(d, d + 8, 2)
        a = np.array([[-z[i, 1], z[i, 0]] @ dual[:, i] for i in idx])
        angles.append(
            {
                "start": side * d,
                "matrix": a.tolist(),
                "sv": np.linalg.svd(a, compute_uv=False).tolist(),
            }
        )
    _, st = rule(n, "base")
    base = start(n)
    decoded = wave(base[:, :8]).T
    guard = o + side * np.arange(25, 40, 2)
    sites = guard[1:-1]
    v = z[sites[0]]
    rho = 2 * ((5 - np.sqrt(7)) / 6) ** 2
    eps = 0.5
    f = np.array([rho * rho, -2 * rho, 1])
    scale = np.sqrt(1 - eps**2 * (v @ v) * (f @ f) / (z[guard] ** 2).sum())
    common = z.copy()
    common[guard] *= scale
    rows = []
    for k in range(4):
        delta = np.zeros_like(z)
        delta[sites[k : k + 3]] = eps * f[:, None] * np.array([-v[1], v[0]])
        p, m = common + delta, common - delta
        x, a = native(st, base, p, guard)
        y, b = native(st, base, m, guard)
        projection = delta.T.ravel() @ L[: 2 * n]
        actual = (a - b).ravel() @ L / 2
        rows.append(
            {
                "k": k,
                "matched": contrasts(p, m, z),
                "rails": contrasts(x, y, decoded),
                "projection": projection.tolist(),
                "actual": actual.tolist(),
                "error": abs(actual - lam * projection).tolist(),
            }
        )
    ans = {
        "n": n,
        "side": side,
        "angles": angles,
        "rows": rows,
        "scale": scale,
        "eps": eps,
    }
    for key in ("projection", "actual"):
        ans[key] = np.linalg.svd(
            np.array([r[key] for r in rows]), compute_uv=False
        ).tolist()
    ans["native_error"] = np.linalg.norm([r["error"] for r in rows])
    print(
        n,
        side,
        ans["projection"],
        ans["actual"],
        np.linalg.norm([r["error"] for r in rows]),
        [max(r[k]["moment"] for r in rows) for k in ("matched", "rails")],
    )
    return ans


if __name__ == "__main__":
    records = [
        evaluate(n, s, *pair)
        for n in (128, 256)
        for pair in [refine(n)]
        for s in (1, -1)
    ]

    def matrix(r):
        return np.array([q["projection"] for q in r["rows"]])

    for a, b in zip(records[:2], records[2:], strict=True):
        err = np.linalg.norm(matrix(a) - matrix(b))
        require(err < 0.001 * b["projection"][1], "ring sensitivity")
        b["ring_difference"] = err
    write("remote_match", {"records": records})
