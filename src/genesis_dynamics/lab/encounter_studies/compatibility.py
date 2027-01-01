"""Selected comparison and false agreements on the two-tick fabric."""

import numpy as np

from ..runtime import digest
from .fabric import OUT, build, require, write

ROOT = 18091043619130531113


a = 0.4434929834323935
BASE = np.array([a, 8 * a / (16 / 11 + 8 * a) - 2**-20])


def play(st, z, g):
    base = BASE
    h = [z]
    for _ in range(2 * g):
        z = st.step(z.ravel()).reshape(64, 2)
        require((abs(abs(z) - base) < [0.01, 0.005]).all(), "tube")
        h.append(z)
    return np.array(h)[::2]


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    csr, st = build(64)
    rng = np.random.default_rng(19424)

    def trial(p, flips, y):
        signs = np.array([1 - 2 * ((ROOT >> i) & 1) for i in range(64)])
        if p:
            signs[32] *= -1
        signs[[i + 32 for i in flips]] *= -1
        u = np.column_stack([signs, y]) * BASE

        h = play(st, u, 12)
        bits = (h[:, :, 0] < 0).astype(int)

        def port(g, i, j):
            return "".join(map(str, bits[g, 32 + i : 33 + j]))

        cuts = []
        for channels in ([0], [1], [0, 1]):
            z = h[9].copy()
            z[33, channels] *= -1
            cuts.append(int(play(st, z, 3)[-1, 32, 0] < 0))
        return {
            "p": p,
            "flips": flips,
            "early": bits[1:3, 32].tolist(),
            "g7": port(7, -3, 5),
            "g8": port(8, -1, 3),
            "comparison": int(bits[9, 33]),
            "output": int(bits[12, 32]),
            "cuts": cuts,
            "x": digest(h[:, :, 0]),
        }

    ref = []
    for p in range(2):
        for flips in [
            [],
            [14],
            [15],
            [16],
            [17],
            ([-4, 3, 12] if p == 0 else [-7, -5, -1]),
        ]:
            row = trial(p, flips, np.ones(64))
            require(row == trial(p, flips, rng.choice([-1, 1], 64)), "Y dependence")
            m = p if len(flips) < 2 else 1 - p
            e = m ^ int(len(flips) == 1)
            b = int(m == e)
            require(
                row["g7"] == f"100{m}111{e}1"
                and row["g8"] == f"{1 - m}{m}1{m | e}{e}"
                and row["comparison"] == row["output"] == b
                and row["cuts"] == [1 - b, b, 1 - b],
                "comparison",
            )
            if len(flips) < 2:
                require(row["early"] == [1, 1], "origin")
            ref.append(row)
            print(
                row["p"],
                flips,
                row["early"],
                row["g7"],
                row["g8"],
                row["comparison"],
                row["output"],
                row["cuts"],
            )
    # A local negative control for extrapolating the comparison to other contexts.
    outside = []
    for p in range(2):
        for i in range(-24, 25):
            if i == 0 or i in range(14, 18):
                continue
            r = trial(p, [i], np.ones(64))
            m, e = map(int, (r["g7"][3], r["g7"][7]))
            outside.append([p, i, m, e, r["comparison"], r["output"]])
    print(
        "outside",
        len(outside),
        sum((m == e) != c for _, _, m, e, c, o in outside),
        sum(c != o for _, _, m, e, c, o in outside),
    )
    write(
        "compatibility",
        {"csr": csr.csr_sha256, "root": str(ROOT), "rows": ref, "outside": outside},
    )


if __name__ == "__main__":
    run()
