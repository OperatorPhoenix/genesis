"""Independent storage and readout, with crossed receiver deletions on bare 19424."""

import numpy as np

from .record import OUT, digest, has, m, pair, require, step, write


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 2304
    x = n // 2
    csr, st = m.compile_stencil(n, m.stencil())

    def seed(k, i, a=0.88):
        return pair(k, x + i, n, a)

    def replay(z):
        yield z
        for _ in range(700):
            z = step(st, z)
            require(not z[[0, -1]].any(), "seam")
            yield z

    slices = (slice(None, x), slice(x, None))
    stores = [seed(7, -401), seed(238, 454)]
    probes = [seed(177, -1004), seed(27, 1107)]

    # Keep isolates for one side each. Neither probe crosses the origin by t700.
    def halves(z):
        h = np.array(list(replay(z)))
        return [h[:, s] for s in slices]

    memory = halves(sum(stores))
    reader = halves(sum(probes))
    paths = {}
    for k in (140, 115, 156):
        paths[k] = []
        for t, z in zip(range(77), replay(seed(k, 3, 0.8))):
            sites = np.flatnonzero(z.any(1))
            require(len(sites) == 2 and sites[1] - sites[0] == 1, "isolated shape")
            paths[k].append(int(sites[0] - x))
            if t % 19 == 0:
                require(has(z, x + 3 - t // 19, k), "isolated mean")
    require(paths[140] == paths[115] and paths[156] != paths[140], "isolated paths")
    rows = []
    for k in (140, 115, 156):
        event = seed(38, 0) + seed(k, 3, 0.8)
        free = halves(event)
        for i, T in enumerate((400, 450)):
            require(
                has(free[i][T], (x + 2 - T, 1 + T)[i], (27, 177)[i]) == (k == 140),
                "source path",
            )
            if k != 140:
                require(not free[i][T:].any(), "source remnants")
        reference = {}
        for receivers in (3, 1, 2, 0):
            for reads in (0, 1, 2, 3):
                z = event.copy()
                for i in range(2):
                    if receivers >> i & 1:
                        z += stores[i]
                    if reads >> i & 1:
                        z += probes[i]
                h = halves(z)
                result = []
                for i, (T, R) in enumerate(((400, 600), (450, 650))):
                    present = bool(receivers >> i & 1)
                    query = bool(reads >> i & 1)
                    q = h[i]
                    key = (i, present, query)
                    signature = digest(q)
                    require(
                        reference.setdefault(key, signature) == signature,
                        "other side influenced history",
                    )
                    until = T if present else (T + R) // 2 - 4
                    expected = free[i][: until + 1].copy()
                    if present:
                        expected += memory[i][: until + 1]
                    if query:
                        expected += reader[i][: until + 1]
                    require(np.array_equal(q[: until + 1], expected), "early influence")
                    r = {
                        "history": signature,
                        "occupied500": bool(
                            q[500, (x - 401, 454)[i] : (x - 401, 454)[i] + 2].any()
                        ),
                        "last_active": int(np.flatnonzero(q.any(axis=(1, 2)))[-1]),
                        "escape": has(q[-1], (x - 304, 407)[i], (177, 27)[i]),
                        "sites700": (np.flatnonzero(q[-1].any(1)) - (x, 0)[i]).tolist(),
                    }
                    if not present:
                        if not query:
                            require(np.array_equal(q, free[i]), "missing receiver")
                        elif k == 140:
                            require(
                                r["last_active"] == (510, 560)[i], "direct collision"
                            )
                        else:
                            require(
                                np.array_equal(q, free[i] + reader[i]),
                                "unopposed reader",
                            )
                    if present:
                        occupied = k != 140
                        before = memory[i][T + 11 : R + 1] * occupied
                        if query:
                            before += reader[i][T + 11 : R + 1]
                        require(np.array_equal(q[T + 11 : R + 1], before), "hold")
                        after = reader[i][R + 12 :] if query else memory[i][R + 12 :]
                        require(
                            np.array_equal(q[R + 12 :], after * (occupied != query)),
                            "output",
                        )
                        require(r["escape"] == (query and not occupied), "read")
                        if not query and not occupied:
                            require(r["last_active"] == T + 10, "write timing")
                    result.append(r)
                rows.append(
                    {"mask": k, "receivers": receivers, "reads": reads, "sides": result}
                )
                print(
                    k,
                    receivers,
                    reads,
                    [(r["last_active"], r["sites700"]) for r in result],
                    flush=True,
                )
    write("agreement", {"csr": csr.csr_sha256, "logs": rows, "paths": paths})


if __name__ == "__main__":
    run()
