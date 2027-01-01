"""Modal port ranks and a quiet temporal difference price at an isolated turn."""

from itertools import combinations

import numpy as np

from .flag_correlation import T, exact
from .flag_selector import EDGES, require, write
from .flag_square import field


def test(k):
    f = (1 + np.cos(k).sum()) / 4
    z = field(k)
    out = []
    for shift in (1, -1):
        for imag in (1, -1):
            lam = shift * (f + 1j * imag * np.sqrt(1 - f * f))
            _, s, vh = np.linalg.svd(z - lam * np.eye(28))
            basis = vh[s < 1e-11]
            proj = basis @ EDGES.T
            groups = [proj[:, :4], proj[:, 2:], proj]
            norms = [np.linalg.svd(g, compute_uv=False) for g in groups]
            ranks = [int(sum(w > 1e-10)) for w in norms]
            require(ranks == ([2, 2, 2] if shift == 1 else [3, 3, 4]), "port ranks")
            best = max(
                combinations(range(6), len(basis)),
                key=lambda c: abs(np.linalg.det(proj[:, c])),
            )
            out.append(
                {
                    "shift": shift,
                    "imag": imag,
                    "dim": len(basis),
                    "ranks": ranks,
                    "sv": [w.tolist() for w in norms],
                    "best": best,
                    "residual": np.max(abs(z @ basis.conj().T - lam * basis.conj().T)),
                }
            )
    return {"k": k, "gradient": 2 - 2 * np.cos(k[0]), "bands": out}


def gradient():
    m = exact()[:3, 0]
    b = 1 / (4 * T)
    r = 1 - b
    tau = 2**-20
    a = np.sqrt(tau * (16 / 11 + 32 * (6 / 55) ** 2) / 16) * 1.00001
    p = a * b / r
    h = 16 * a * a / (16 / 11 + 32 * (6 / 55) ** 2) - tau
    y = 4 * h / (8 + 16 * h)
    s = 2 * y / (1 + y * y)
    loss = 2 * y * y / (1 + y * y)
    alpha = s * a - loss * p
    beta = s * p + loss * a
    # Quiet output -a X/r. K=2I-V-V*, Kf=0. Order VP,P.
    gram = np.array([[2, -1 - float(m[2])], [-1 - float(m[2]), 2]])
    d = np.array([alpha, beta])
    change = 2 * (-a / r) * gram[1] @ d + d @ gram @ d
    norm_change = 2 * (p * alpha - a * beta) + d @ d
    require(change > 0 and abs(norm_change) < 1e-32, "turn price")
    return {
        "a": a,
        "p": p,
        "h": h,
        "VP": alpha,
        "P": beta,
        "lag2": str(m[2]),
        "gradient_change": change,
        "norm_change": norm_change,
    }


def main():
    runs = [
        test(k)
        for k in [
            [0.3, 0.7, 1.1],
            [1.2, -0.8, 2.1],
            [-1.7, 2.5, 0.4],
            [0.04, 0.07, -0.1],
        ]
    ]
    control = gradient()
    print(
        control,
        [
            (t["bands"][0]["best"], t["bands"][2]["best"], t["bands"][2]["sv"][2][-1])
            for t in runs
        ],
    )
    write(
        "turn_weight",
        {
            "runs": runs,
            "control": control,
            "scope": "Ranks xy,yz,union on generic samples. Best direction indices by determinant. Temporal gradient contrast on assumed isolated turn, not native or a proof of isolation.",
        },
    )


if __name__ == "__main__":
    main()
