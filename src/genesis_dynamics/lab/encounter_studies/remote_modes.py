"""Finite-ring remote access to the occupied derivative, normalized dual of unit right modes."""

import numpy as np

from .gap_mode import require, rule, source, wave, write
from .gap_release import start
from .plane import OUT
from .source_response import modes


def scan(n):
    lam, L, R, _ = modes(n)
    L *= np.sign(R[abs(R).argmax(axis=0), np.arange(2)])
    a = L.reshape(5, n, 2)[:2]
    z = source()[0, :, 2:]
    rho = 2 * ((5 - np.sqrt(7)) / 6) ** 2
    rows = []
    for sign in (1, -1):
        for d in range(20, 33):
            j = sign * d
            i = n // 2 + j
            x, y = z[64 + j]
            v = a[:, i]
            u = a[:, i + sign * 2] - rho * v
            dest = z[64 + j + 2 * sign]
            require(np.linalg.norm(dest - rho * z[64 + j]) < 1e-18, "tail")
            rows.append(
                {
                    "j": j,
                    "pure": v.tolist(),
                    "pair": u.tolist(),
                    "scale": ([x, y] @ v).tolist(),
                    "angle": ([-y, x] @ v).tolist(),
                    "pair_det": np.linalg.det(u),
                }
            )
    np.savez_compressed(OUT / f"remote_{n}.npz", L=L, lam=lam)
    return {"n": n, "rows": rows, "beta": lam.tolist()}


def validate():
    n = 256
    _, st = rule(n, "base")
    base = start(n)
    with np.load(OUT / "remote_256.npz") as arc:
        L, lam = arc["L"], arc["lam"]
    rows = []
    for j in [20, -20, 21, -21, 24, -24]:
        i = 128 + j
        for axis in ("xy", "xx", "yy"):
            k = i if axis == "xy" else i + 2 * np.sign(j)
            b, c = int(axis[0] == "y"), int(axis[1] == "y")
            for angle in (0.1, 0.05):
                trials = []
                for sign in (1, -1):
                    q = base.copy()
                    a = wave(q[:, :8]).copy()
                    u, v = a[b, i], a[c, k]
                    t = sign * angle
                    a[b, i], a[c, k] = (
                        u * np.cos(t) - v * np.sin(t),
                        v * np.cos(t) + u * np.sin(t),
                    )
                    for channel, site in ((b, i), (c, k)):
                        mean = q[site, :2].mean()
                        r = (q[site, 0] - q[site, 1]) / 2
                        q[site, 4 + 2 * channel : 6 + 2 * channel] = (
                            mean + np.array([1, -1]) * r * a[channel, site]
                        )
                    z = wave(q[:, :8])
                    budget = lambda x: (x.reshape(2, -1, 2) ** 2).sum((0, 1))
                    require(
                        abs(budget(z) - budget(wave(base[:, :8]))).max() < 1e-14,
                        "budget",
                    )
                    for m in range(8):
                        old = (q[:, 0] - q[:, 1]) / 2
                        q = st.step(q.ravel()).reshape(q.shape)
                        require(q[:, :22].min() > 0, "guard")
                    core = [wave(q[:, :8])[:, 124:133]]
                    end = q
                    if axis == "xy":
                        for _ in range(36):
                            for _ in range(2):
                                end = st.step(end.ravel()).reshape(q.shape)
                                require(end[:, :22].min() > 0, "incoming branch")
                            core.append(wave(end[:, :8])[:, 124:133])
                    trials.append(
                        (
                            z,
                            np.vstack(
                                (
                                    -wave(q[:, :8]),
                                    (q[:, 0] - q[:, 1]) / 2,
                                    q[:, 22],
                                    old,
                                )
                            ),
                            np.array(core),
                        )
                    )
                core_delta = (
                    np.linalg.norm(trials[0][2] - trials[1][2], axis=(1, 2)) / 2
                )
                require(core_delta[0] == 0, "initially remote")
                p = (trials[0][0] - trials[1][0]).ravel() @ L[: 2 * n] / 2
                y = (trials[0][1] - trials[1][1]).ravel() @ L / 2
                rows.append(
                    {
                        "j": j,
                        "axis": axis,
                        "angle": angle,
                        "initial": p.tolist(),
                        "actual": y.tolist(),
                        "core_half_norm_from_t8_step2": core_delta.tolist(),
                        "error": abs(y - lam * p).tolist(),
                    }
                )
    write("remote_native", {"rows": rows})
    for a in ("xy", "xx", "yy"):
        rel = np.array(
            [r["error"] / np.abs(r["initial"]) for r in rows if r["axis"] == a]
        )
        require(rel.max() < 0.01, "native projection")
        print(a, rel.max(0))


if __name__ == "__main__":
    write("remote_modes", {"records": [scan(n) for n in (128, 256)]})
    validate()
