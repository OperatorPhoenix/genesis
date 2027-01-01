"""Unconditioned label-exchangeable contact laws. Fixed root zero before sampling."""

from collections import deque
from statistics import median

import numpy as np

from ..kernel import law
from ..runtime import require
from .audit import write
from .screen import OUT


def sample(n, kind, seed):
    rng = np.random.default_rng(seed)
    rows = [set() for _ in range(n)]
    d = int(kind[-1])
    if kind.startswith("row"):
        # Uniform distinct sources per receiver. Independent across receivers.
        while True:
            v = rng.integers(0, n - 1, (n, d))
            if d == 1 or (v[:, 0] != v[:, 1]).all():
                break
        v += v >= np.arange(n)[:, None]
        for row, ids in zip(rows, v):
            row.update(map(int, ids))
    else:
        for _ in range(d):
            for i, j in rng.permutation(n).reshape(-1, 2).tolist():
                rows[i].add(j)
                rows[j].add(i)
    return rows


def bfs(rows):
    dist = [-1] * len(rows)
    dist[0] = 0
    todo = deque([0])
    while todo:
        i = todo.popleft()
        for j in rows[i]:
            if dist[j] < 0:
                dist[j] = dist[i] + 1
                todo.append(j)
    return dist


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    data = []
    for kind in ("row1", "row2", "match1", "match2", "match3"):
        for n in (64, 256, 1024, 4096):
            samples = []
            for seed in range(16):
                rows = sample(n, kind, 9800 + seed)
                outgoing = [set() for _ in rows]
                for i, row in enumerate(rows):
                    for j in row:
                        outgoing[j].add(i)
                weak = [r | o for r, o in zip(rows, outgoing)]
                past = bfs(rows)
                future = bfs(outgoing)
                weakdist = bfs(weak)
                # Swap a contact and a noncontact while fixing receiver zero.
                j = next(iter(rows[0]))
                k = next(i for i in range(1, n) if i not in rows[0])
                require(j != k, "broken fixed permutation")
                if n == 256:
                    csr = law.compile_incoming_to_csr(
                        n, [[(1, 8, (q,)) for q in sorted(row)] for row in rows]
                    )
                    law.ConstraintAuditor.audit(csr)
                    st = law.FastCSRStepperF64(csr)
                    z = np.zeros(n)
                    z[0] = 0.8
                    arrivals = np.full(n, -1)
                    for t in range(max(future) + 1):
                        arrivals[(arrivals < 0) & (z > 0.5)] = t
                        z = st.step(z)
                    require(arrivals.tolist() == future, "native first arrival")
                samples.append(
                    {
                        "seed": seed,
                        "swap": [j, k],
                        "past": sum(t >= 0 for t in past),
                        "future": sum(t >= 0 for t in future),
                        "weak": sum(t >= 0 for t in weakdist),
                        "reach": max(future),
                        "weak_radius": max(weakdist),
                        "balls": [
                            sum(0 <= t <= r for t in future)
                            for r in (1, 2, 4, 8, 16, 32)
                        ],
                        "max_degree": max(map(len, weak)),
                        "min_degree": min(map(len, weak)),
                        "triangles_at_root": sum(
                            len(weak[i] & weak[0]) for i in weak[0]
                        )
                        // 2,
                    }
                )
            means = {
                k: median(s[k] for s in samples)
                for k in (
                    "past",
                    "future",
                    "weak",
                    "reach",
                    "weak_radius",
                    "max_degree",
                )
            }
            print(kind, n, list(means.values()), flush=True)
            data.append({"kind": kind, "n": n, "medians": means, "samples": samples})
    write("contact_priors", data)


if __name__ == "__main__":
    run()
