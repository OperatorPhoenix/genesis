"""Two evaluations of the same sign inputs on one prepared fabric."""

from itertools import product

import numpy as np

from .compatibility import BASE, OUT, build, play, require, write

ROOT = 17205360001980041135


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    csr, st = build(64)

    def table(z):
        answers = []
        for i, j in product((0, 1), repeat=2):
            v = z.copy()
            v[[31, 35], 0] = abs(v[[31, 35], 0]) * np.array([1 - 2 * i, 1 - 2 * j])
            answers.append(str(int(play(st, v, 2)[-1, 32, 0] < 0)))
        return "".join(answers)

    rows = []
    for q, z, p in product((0, 1), repeat=3):
        signs = np.array([1 - 2 * ((ROOT >> i) & 1) for i in range(64)])
        signs[[51, 12, 35]] *= 1 - 2 * np.array([q, z, p])
        h = play(st, np.column_stack([signs, np.ones(64)]) * BASE, 15)
        b = (h[:, :, 0] < 0).astype(int)

        def window(t, r, b=b):
            return "".join(map(str, b[t, 32 - r : 33 + r]))

        cuts = []
        branches = []
        v = h[2].copy()
        v[32, 0] *= -1
        alternate = play(st, v, 13)
        require(
            np.array_equal(
                (alternate[-1, :, 0] < 0)[32], bool((1 - p) ^ z if q else z)
            ),
            "g2 intervention",
        )
        for flips in ([-8], [5], [-8, 5]):
            v = h[10].copy()
            v[np.array(flips) + 32, 0] *= -1
            path = play(st, v, 5)
            cuts.append(int(path[-1, 32, 0] < 0))
            branches.append(
                [table(path[3]), (path[3, [31, 35], 0] < 0).astype(int).tolist()]
            )
        row = {
            "q": q,
            "z": z,
            "p": p,
            "inputs": b[[0, 13]][:, [31, 35]].tolist(),
            "first": table(h[0]),
            "second": table(h[13]),
            "g2": window(2, 32),
            "g10": window(10, 10),
            "g13": window(13, 4),
            "out": int(b[15, 32]),
            "cuts": cuts,
            "branches": branches,
            "origin_cut": int(alternate[-1, 32, 0] < 0),
        }
        k = p ^ z
        require(
            row["first"] == "1101"
            and int(row["g2"][32]) == p
            and row["inputs"][0] == [1, p],
            "first",
        )
        if p:
            require(
                [j for j, (u, w) in enumerate(zip(rows[-1]["g2"], row["g2"])) if u != w]
                == [32],
                "only origin",
            )
        if not q:
            require(
                row["g10"] == f"10{k}000110100010{1 - p}10111"
                and row["g13"] == f"1{k}01000{p}1",
                "context",
            )
            require(
                row["inputs"][1] == [1, p]
                and row["second"] == ("0010" if k else "0001")
                and row["out"] == z
                and cuts == [1 - z, 1 - z, z],
                "relay",
            )
        else:
            require(
                row["inputs"][1] == [1, 0]
                and row["second"] == ("0110" if k else "1001")
                and row["out"] == k
                and cuts == [1 - k, k, 1 - k],
                "query",
            )
        require(row["g10"][6:15] == "110100010", "center")
        if not q:
            for (tab, inputs), (left, right) in zip(branches, [(1, 0), (0, 1), (1, 1)]):
                require(
                    tab == ("0010" if k ^ left else "0001")
                    and inputs == [1, p ^ right],
                    "separate causes",
                )
        rows.append(row)
        print(
            q,
            z,
            p,
            row["inputs"],
            row["first"],
            row["second"],
            b[2, 32],
            row["g10"],
            row["g13"],
            row["out"],
            cuts,
        )
        if p:
            print(
                "diff",
                [
                    j - 32
                    for j, (a, c) in enumerate(zip(rows[-2]["g2"], row["g2"]))
                    if a != c
                ],
            )
    write("consequence", {"csr": csr.csr_sha256, "root": str(ROOT), "rows": rows})


if __name__ == "__main__":
    run()
