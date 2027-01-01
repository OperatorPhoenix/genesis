"""Restricted singular gains, fixed occupied class budgets, native time. No stability inference."""

import ctypes
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

from .gap_recoil import c, tau
from .pair_clocks import mix, require, step, template, write
from .pair_removal import flat, powers, views
from .source_response import modes

N = 14848
J = np.arange(N) - N // 2


def eigbasis():
    _lam, _, R, _ = modes(128)
    base = template(128, 0, 0)
    old = template(128, 7, 0)[0]
    out = []
    for vec in R.T:
        x, y, r, h, l = vec.reshape(5, -1)
        a = old + 1j * 1e-22 * l
        u, v = np.roll(a, 1), np.roll(a, -1)
        s = 40 * u * v / (c + 152 * (1.2 * u - tau) * (1.2 * v - tau))
        d = np.stack([r, s.imag / 1e-22, h, x, y])
        q = flat(base) + 1j * 1e-22 * np.vstack([d, np.zeros((2, 128))])
        q = step(step(views(q)))
        out.append((d, flat(q).imag[:5] / 1e-22))
    return out


def columns(z, sides, ev):
    cols = []
    labels = []
    for side in sides:
        center = N // 2 + side
        for i, pair in enumerate(ev):
            col = np.zeros_like(z[:5])
            col[:, center - 64 : center + 64] = pair[int(side != 0)]
            col[2, z[2] == 0] = 0
            for k in (0, 1):
                w = z[3:5, k::2]
                d = col[3:, k::2]
                d -= w * ((d * w).sum() / (w * w).sum())
            cols.append(col)
            labels.append([side, "mode", i])
        for offset in (0, -1, 1, -2, 2):
            at = center + offset
            col = np.zeros_like(z[:5])
            col[3:, at] = [-z[4, at], z[3, at]]
            cols.append(col)
            labels.append([side, "turn", offset])
    C = np.array(cols).transpose(2, 1, 0).reshape(N * 5, -1)
    C /= np.linalg.norm(C, axis=0)
    Q, R = np.linalg.qr(C)
    require(np.min(abs(np.diag(R))) > 1e-6, "dependent")
    # Householder QR may create roundoff entries beyond the launch support.
    Q = C @ np.linalg.inv(R)
    require(abs(Q.T @ Q - np.eye(len(cols))).max() < 1e-11, "basis")
    return np.ascontiguousarray(Q.reshape(N, 5, -1)), R, labels


def measure(z, B, R, sides):
    D = B.reshape(-1, len(R))
    vals, vec = np.linalg.eigh(D.T @ D)
    w = vec[:, -1]
    delta = (D @ w).reshape(N, 5).T
    gain = float(np.linalg.norm(delta))
    obs = []
    outer = np.ones(N, dtype=bool)
    for side in sides:
        ix = abs(J - side) <= 8
        outer &= abs(J - side) > 24
        x = z[3:5, ix]
        d = delta[3:, ix]
        p = np.sum(x * x, axis=0)
        u = J[ix] - side
        center = p @ u / p.sum()
        dc = 2 * ((x * d).sum(0) @ (u - center)) / p.sum()
        # Independent local phase and radial contributions to the wave norm.
        den = np.sqrt(p)
        rad = (x * d).sum(0) / den
        ang = (x[0] * d[1] - x[1] * d[0]) / den
        obs.append(
            [
                float(center),
                float(dc),
                float(np.linalg.norm(rad)),
                float(np.linalg.norm(ang)),
                float(np.linalg.norm(delta[:3, ix])),
            ]
        )
    edge = float(np.linalg.norm(delta[3:, outer]))
    power = float((z[3:5, outer] ** 2).sum())
    tangent = np.stack(
        [(z[3:5, k::2].T[:, :, None] * B[k::2, 3:]).sum((0, 1)) for k in (0, 1)]
    )
    require(abs(tangent).max() < 1e-8 * gain and not B[[0, -1]].any(), "parity / halo")
    return {
        "gain": gain,
        "singular": np.sqrt(np.maximum(vals, 0)).tolist(),
        "individual": np.sqrt(np.diag(R.T @ (D.T @ D) @ R)).tolist(),
        "weights": np.linalg.solve(R, w).tolist(),
        "local": obs,
        "outer": edge,
        "power": power,
    }


def run(march, advance):
    ev = eigbasis()
    base = flat(mix(N, 24, 2))
    delayed = base.copy()
    march(delayed, 1792)
    rows = []
    for mode, sides in (
        ("pair", [0, 24]),
        ("iso", [0]),
        ("iso", [24]),
        ("reset", [0]),
        ("reset", [24]),
        ("delayed", [0, 24]),
        ("cut", [0]),
        ("cut", [24]),
    ):
        side = sides[0]
        solo = flat(template(N, 2 if side else 0, side))
        z = (base if mode == "pair" else solo if mode == "iso" else delayed).copy()
        if mode in ("cut", "reset"):
            mask = J > 10 if not side else J <= 10
            z[:, mask] = solo[:, 0, None]
            if mode == "reset":
                for i, factor in enumerate(np.sqrt(powers(solo) / powers(z))):
                    z[3:5, i::2] *= factor
        B, R, labels = columns(z, sides, ev)
        # Complex-step comparison on the first eight native ticks.
        direction = B @ np.linspace(0.1, 1, len(R))
        q = z + 1j * 1e-22 * np.vstack([direction.T, np.zeros_like(z[5:])])
        for _ in range(8):
            q = flat(step(views(q)))
        margin = np.ones(1)
        logs = []
        t = 0
        for target in (8, 1792, 4096, 6144, 8192, 10240, 12288):
            advance(z, B, target - t, margin)
            t = target
            if t == 8:
                require(
                    abs(z - q.real).max() < 1e-13
                    and abs(
                        (B @ np.linspace(0.1, 1, len(R))).T - q.imag[:5] / 1e-22
                    ).max()
                    < 1e-12,
                    "tangent check",
                )
            row = measure(z, B, R, sides)
            logs.append(dict(t=t, **row))
            if t >= 8192:
                print(
                    mode,
                    sides,
                    t,
                    row["gain"],
                    row["individual"][2],
                    row["outer"],
                    flush=True,
                )
        rows.append(
            {
                "mode": mode,
                "sides": sides,
                "labels": labels,
                "margin": float(margin[0]),
                "logs": logs,
            }
        )
        write("clock_variation", {"rows": rows})


def main():
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "variation.dll"
        subprocess.run(
            [
                "gcc",
                "-O3",
                "-march=native",
                "-ffp-contract=off",
                "-shared",
                "-fPIC",
                str(Path(__file__).with_name("paired_variation.c")),
                "-o",
                str(path),
            ],
            check=True,
        )
        dll = ctypes.CDLL(str(path))
        arr = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
        dll.march.argtypes = [ctypes.c_int] * 2 + [arr] * 2
        dll.tangent.argtypes = [ctypes.c_int] * 3 + [arr] * 5

        def march(z, t):
            require(dll.march(N, t, z, np.empty_like(z)), "branch")

        def advance(z, B, t, m):
            require(
                z.shape == (7, N)
                and B.shape[:2] == (N, 5)
                and dll.tangent(
                    N, t, B.shape[-1], z, np.empty_like(z), B, np.empty_like(B), m
                ),
                "guard",
            )

        try:
            run(march, advance)
        finally:
            if sys.platform == "win32":
                import _ctypes

                _ctypes.FreeLibrary(dll._handle)


if __name__ == "__main__":
    main()
