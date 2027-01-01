"""Finite stroboscopic projection onto real odd spatial gap modes of the unloaded clock."""

import numpy as np

from .gap_floquet import spectrum
from .gap_probe import pulse
from .gap_reader import J, N, inject, packet, require, rule, start, wave, write


def run(distant=False):
    sites, mat, lam, v = spectrum(N, 1)
    k = np.argsort(-np.angle(lam))[:2]
    vec = v[:, k]
    lam = lam[k]
    basis = np.sqrt(2) * np.column_stack([vec.real, vec.imag])
    require(abs(basis.T @ basis - np.eye(4)).max() < 1e-11, "real span")
    local = abs(J[sites].repeat(2)) <= 8
    csr, st = rule(N, "base")
    left = packet(-25, 20)
    right = np.stack([-left[1, (-J + N // 2) % N], left[0, (-J + N // 2) % N]])
    reader = packet(-82, 18) * 0.0005
    x = np.zeros_like(left)
    x[0, N // 2 - 1] = 1
    y = np.zeros_like(left)
    y[1, N // 2 + 1] = 1
    rows = []
    cases = (
        ("near", left, 0.004, 361),
        ("far", packet(-55, 20), 0.004, 321),
        ("pulse", pulse(J, 1), 0.0005, 321),
        ("plus", x + y, 0.01, 121),
        ("minus", x - y, 0.01, 121),
        ("Lread", left, 0.004, 361),
        ("Rread", right, 0.004, 361),
    )
    if distant:
        cases = [("remote", packet(-85, 20), e, 361) for e in (0.004, 0.001)]
    for name, w, eps, end in cases:
        for e in [eps] if name.endswith("read") else [eps, eps / 2]:
            z = start(N)
            inject(z, w * e + (reader if name.endswith("read") else 0), 1.0)
            initial = w[:, sites].T.ravel() * e
            norm = np.linalg.norm(initial)
            lin = initial.copy()
            seed = vec.conj().T @ initial
            trace = []
            for t in range(1, end + 1):
                z = st.step(z.ravel()).reshape(z.shape)
                require(z[:, :22].min() > 0, "rails")
                if t % 8 != 1:
                    continue
                a = wave(z[:, :8])[:, sites].T.ravel()
                require(abs(np.linalg.norm(a) / norm - 1) < 1e-8, "class")
                target = seed * lam ** (t // 8)
                require(
                    abs(vec.conj().T @ lin - target).max() < norm * 1e-11,
                    "linear drift",
                )
                c = vec.conj().T @ a
                projected = basis @ (basis.T @ a)

                def power(q, scale=norm):
                    return float(np.linalg.norm(q) ** 2 / scale**2)

                trace.append(
                    {
                        "t": t,
                        "seed": 2 * power(target),
                        "fraction": 2 * power(c),
                        "modes": (2 * abs(c / norm) ** 2).tolist(),
                        "excess_amp": float(np.sqrt(2) * np.linalg.norm(c - target)),
                        "inside": power(a[local]),
                        "bound_inside": power(projected[local]),
                        "residual_inside": power((a - projected)[local]),
                        "linear_inside": power(lin[local]),
                    }
                )
                lin = mat @ lin
            rows.append({"name": name, "eps": e, "norm": float(norm), "trace": trace})
            print(name, e, trace[-1], flush=True)
            write(
                "gap_remote" if distant else "gap_projection",
                {"csr": csr.csr_sha256, "rows": rows},
            )


if __name__ == "__main__":
    import sys

    run("--remote" in sys.argv)
