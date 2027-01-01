"""Uncolored reciprocal edge competition on a fixed sparse candidate graph."""

import numpy as np

from .contact_priors import OUT, bfs, law, sample, write


def component_size(graph):
    seen = set()
    largest = 0
    for i in range(len(graph)):
        if i in seen:
            continue
        count = 0
        stack = [i]
        while stack:
            j = stack.pop()
            if j in seen:
                continue
            seen.add(j)
            count += 1
            stack.extend(graph[j] - seen)
        largest = max(count, largest)
    return largest


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    logs = []
    for n in (128, 512, 2048):
        previous = None
        for seed in range(16):
            rows = sample(n, "match3", 9800 + seed)
            edges = sorted((i, j) for i, row in enumerate(rows) for j in row if i < j)
            slots = [set() for _ in rows]
            for e, (i, j) in enumerate(edges):
                slots[i].add(e)
                slots[j].add(e)
            incoming = [
                [(1, 4, (e,))]
                + [(0, 5, (q,)) for q in sorted((slots[i] | slots[j]) - {e})]
                for e, (i, j) in enumerate(edges)
            ]
            csr = law.compile_incoming_to_csr(len(edges), incoming)
            law.ConstraintAuditor.audit(csr)
            st = law.FastCSRStepperF64(csr)
            z = np.random.default_rng(33210 + seed).uniform(0.15, 0.75, len(edges))
            snaps = []
            for t in range(513):
                if t in (0, 32, 160, 512):
                    graph = [set() for _ in rows]
                    for w, (i, j) in zip(z, edges):
                        if w > 0:
                            graph[i].add(j)
                            graph[j].add(i)
                    deg = np.bincount(list(map(len, graph)), minlength=4)
                    snaps.append(
                        [
                            t,
                            deg.tolist(),
                            max(bfs(graph)),
                            float(abs(st.step(z) - z).max()),
                            component_size(graph),
                        ]
                    )
                if t < 512:
                    z = st.step(z)
            union = None
            if seed % 2 == 0:
                previous = graph
            else:
                union = component_size([a | b for a, b in zip(previous, graph)])
            logs.append({"n": n, "seed": seed, "snaps": snaps, "paired_union": union})
        print(
            n,
            np.sum([r["snaps"][-1][1] for r in logs[-16:]], axis=0),
            max(r["snaps"][-1][2] for r in logs[-16:]),
            flush=True,
        )
    write("sparse_competition", logs)


if __name__ == "__main__":
    run()
