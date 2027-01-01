"""Early writer, stationary record and destructive flying read on bare 19424."""

import numpy as np

from ..runtime import digest, require
from .audit import write
from .nextscan import CASES, m, step
from .screen import OUT

WRITERS = [(8, 0.42075), (10, 0.40729)]


def pair(mask, x, n, a=0.88):
    return np.sign(m.seed(mask, x=x, n=n)) * a


def has(z, x, k):
    q = z[x : x + 2].ravel()
    return bool(abs(q).min() > 0.5 and int((q < 0) @ (1 << np.arange(8))) == k)


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 1792
    x = 660
    csr, st = m.compile_stencil(n, m.stencil())

    def launch(s, k=17, a=0.88):
        return pair(k, x + s, n, a)

    def replay(z, t):
        yield z
        for _ in range(t):
            z = step(st, z)
            require(not z[[0, -1]].any(), "seam")
            yield z

    store = launch(455)
    memory = list(replay(store, 562))
    probe = {t: list(replay(launch(458 + t, 27), t + 41)) for t in (501, 521)}
    logs = []
    for j, (gap, c) in enumerate(WRITERS):
        for a, b in CASES:
            bit = (a > 0.8805, b > 0.8005)[j]
            start = launch(0, 38, a) + launch(3, 140, b) + launch(gap, 17, c)
            writer = list(replay(start, 450))
            full = list(replay(start + store, 562))
            require(
                all(np.array_equal(q + r, s) for q, r, s in zip(writer, memory, full)),
                "store influenced writer",
            )
            require(
                has(writer[-1], x + 452, 78) == bit and has(writer[-1], x - 448, 27),
                "writer",
            )
            for t in range(461, 563):
                require(
                    np.array_equal(
                        full[t][x + 390 :], memory[t][x + 390 :] * (not bit)
                    ),
                    "record",
                )
            checks = []
            for T, reader in probe.items():
                h = list(replay(start + store + reader[0], T + 41))
                require(
                    all(
                        np.array_equal(h[t], full[t] + reader[t]) for t in range(T + 1)
                    ),
                    "intrusion",
                )
                require(
                    has(h[T], x + 458, 27) and has(h[T], x + 455, 238) != bit, "phase"
                )
                for t in range(T + 11, T + 42):
                    require(
                        np.array_equal(h[t][x + 390 :], reader[t][x + 390 :] * bit),
                        "read",
                    )
                escaped = has(h[-1], x + 417, 27)
                require(escaped == bit, "escaping reader")
                checks.append({"T": T, "escaped": escaped, "endpoint": digest(h[-1])})
            print(j, a, b, bit, flush=True)
            logs.append(
                {
                    "j": j,
                    "a": a,
                    "b": b,
                    "pulse": has(writer[-1], x + 452, 78),
                    "occupied": has(full[500], x + 455, 17),
                    "reads": checks,
                }
            )
    write("record", {"csr": csr.csr_sha256, "logs": logs})


if __name__ == "__main__":
    run()
