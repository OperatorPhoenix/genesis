"""Periodic connected support and a conservative lineage graph. No nearest-identity guesses."""

import numpy as np

from .kernel import law
from .runtime import require, winding
from .worlds import audit


def neighbors(i, n):
    y, x = divmod(i, n)
    return (
        y * n + (x - 1) % n,
        y * n + (x + 1) % n,
        (i + n) % (n * n),
        (i - n) % (n * n),
    )


def regions(frame, floor):
    n = len(frame)
    require(
        frame.ndim == 3
        and frame.shape[1] == n
        and n >= 4
        and floor >= 0
        and np.isfinite(frame).all(),
        "square grid",
    )
    sites = set(map(int, np.flatnonzero(np.linalg.norm(frame, axis=2) > floor)))
    result = []
    while sites:
        start = min(sites)
        sites.remove(start)
        todo = [start]
        for i in todo:
            for j in neighbors(i, n):
                if j in sites:
                    sites.remove(j)
                    todo.append(j)
        q = None
        if len(todo) == 4 and frame.shape[2] >= 2:
            for i in todo:
                _, r, d, _ = neighbors(i, n)
                loop = [i, r, neighbors(r, n)[2], d]
                if set(todo) == set(loop):
                    q = winding(frame.reshape(n * n, -1)[loop, :2])
                    break
        center = []
        for a in divmod(np.array(todo), n):
            v = np.exp(2j * np.pi * a / n).mean()
            center.append(
                None if abs(v) < 1e-10 else float(np.angle(v) * n / (2 * np.pi) % n)
            )
        result.append({"sites": sorted(todo), "center": center, "q": q})
    return result


def track(history, floor=0.0):
    snapshots = []
    prev = []
    for t, z in enumerate(history):
        n = len(z)
        cur = regions(z, floor)
        # One hop or diagonal per tick. Multiple feasible matches end identity.
        lookup = {i: j for j, p in enumerate(prev) for i in p["sites"]}
        children = [[] for _ in prev]
        for k, p in enumerate(cur):
            possible = set()
            for i in p["sites"]:
                l, r, d, u = neighbors(i, n)
                possible.update(
                    (i, l, r, d, u, *neighbors(d, n)[:2], *neighbors(u, n)[:2])
                )
            parents = sorted({lookup[i] for i in possible if i in lookup})
            p["parents"] = parents
            for j in parents:
                children[j].append(k)
        for k, p in enumerate(cur):
            ids = p["parents"]
            p["id"] = [t, k]
            p["unwrapped"] = p["center"]
            p["event"] = "birth"
            if not ids:
                continue
            j = ids[0]
            a = prev[j]
            if len(ids) > 1 or len(children[j]) > 1:
                p["event"] = (
                    "merge_or_ambiguous" if len(ids) > 1 else "split_or_ambiguous"
                )
                continue
            p["id"] = a["id"]
            p["event"] = "linked"
            p["unwrapped"] = [
                None
                if None in (v, x, y) or abs((y - x) % n - n / 2) < 1e-10
                else v + (y - x + n / 2) % n - n / 2
                for v, x, y in zip(a["unwrapped"], a["center"], p["center"])
            ]
        snapshots.append(
            {"regions": cur, "lost": [j for j, x in enumerate(children) if not x]}
        )
        prev = cur
    return snapshots


def nerve_report(hist, predicted_edges=(), floor=0.1):
    """Adapt THEIA to current Hodge Euler keys and five-argument chart comparison."""
    from itertools import combinations

    from arche_dynamics.enclosures import (
        compute_simplicial_hodge_betti,
    )
    from arche_dynamics.enclosures import (
        audit_map_vs_territory_nerve,
    )

    x = abs(np.asarray(hist, float))
    require(
        x.ndim == 2
        and len(x) > 0
        and x.shape[1] <= 16
        and np.isfinite(x).all()
        and floor >= 0,
        "nerve budget",
    )
    vertices = list(range(x.shape[1]))
    edges = set()
    triangles = set()
    transitions = set()
    prev = None
    for row in x:
        active = list(map(int, np.flatnonzero(row > floor)))
        edges.update(combinations(active, 2))
        triangles.update(combinations(active, 3))
        if active:
            dominant = int(row.argmax())
            if prev is not None and dominant != prev:
                transitions.add(tuple(sorted([prev, dominant])))
            prev = dominant
    visited = list(map(int, np.flatnonzero(x.max(0) > floor)))
    h = compute_simplicial_hodge_betti(visited, sorted(edges), sorted(triangles))
    require(h["euler_poincare_match"], "Euler mismatch")
    return {
        "vertices": visited,
        "edges": sorted(edges),
        "triangles": sorted(triangles),
        "betti": list(h["betti"]),
        "euler": h["euler_fvec"],
        "dominant_transitions": sorted(transitions),
        "map": audit_map_vs_territory_nerve(
            vertices, predicted_edges, [], sorted(transitions), []
        ),
    }


def loops():
    from .bench import owners

    owners()
    from theia_dynamics import gluing, topology

    rows = [[(1, 3, (1,))], [(1, 3, (0,))], [(1, 8, (2, 2))], [(1, 1, (0, 1))]]
    csr, st = audit(law.GeneralHypergraphSpec.from_incoming(4, rows))
    z = np.array([0.8, 0.8, 0.8, 0.0])
    histories = []
    for start in (z, z * [0, 0, 1, 1]):
        hist = [start]
        for _ in range(12):
            hist.append(st.step(hist[-1]))
        histories.append(
            {
                "nerve": nerve_report(hist, predicted_edges=[(0, 1), (0, 3), (1, 3)]),
                "dark": topology.certify_dark_persistent_cores(csr, start.astype("f")),
                "active": np.flatnonzero(hist[-1]),
                "history": hist,
            }
        )
    ring = np.array([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]], float)
    nerve = nerve_report(list(ring))
    require(nerve["betti"] == [1, 1, 0], "nerve control")
    return {
        "csr": csr.csr_sha256,
        "loops": gluing.audit_origin_order1_jacobian_and_strong_loops(csr),
        "prepared": histories,
        "cycle": nerve,
    }


def verify():
    from .evidence import index, read

    topology = loops()
    toy = np.zeros((8, 12, 12, 2))
    for frame, xs in zip(toy, [[11, 3], [0, 2], [1], [0, 2], [], [2], [3], [4]]):
        frame[4, xs, 0] = 1
    toy[-2, 4, 3, 0] = 1e-5
    demo = track(toy)
    require(
        abs(demo[1]["regions"][0]["unwrapped"][1] - 12) < 1e-9
        and demo[2]["regions"][0]["event"].startswith("merge")
        and demo[3]["regions"][0]["event"].startswith("split")
        and len(demo[4]["lost"]) == 2
        and len(track(toy, 0.001)[6]["lost"]) == 1,
        "association",
    )
    reports = []
    for key, (name, r) in index().items():
        if name != "pairs":
            continue
        h = read(name, r)[3]
        record = {"key": key, "original": r["end"], "sha": r["hashes"][3], "levels": []}
        for floor in (0.0, 0.001, 0.25):
            snapshots = track(h, floor)
            record["levels"].append(
                {
                    "floor": floor,
                    "counts": [len(x["regions"]) for x in snapshots],
                    "last": snapshots[-1],
                    "ambiguities": sum(
                        "ambiguous" in p["event"]
                        for a in snapshots
                        for p in a["regions"]
                    ),
                }
            )
        reports.append(record)
    return {"records": reports, "demo": demo, "topology": topology}
