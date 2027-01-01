"""Finite Bloch checks for folded, explicit range-one updates in common cells."""

import hashlib
import json
from math import acos, cos, sin, sqrt

import numpy as np

from .fabric_freeze import ROOT
from .sign_gate import OUT, require


def blocks(n, a):
    # Generate the three macrocell taps by propagating all unit columns at once.
    idx = np.arange(0, n, 1 if n % 2 else 2)
    d = 2 * len(idx)
    x = np.zeros((3 * n, 2, d))
    x[n + idx] = np.eye(d).reshape(-1, 2, d)
    b = sqrt(1 - a * a)
    for _ in range(n):
        l, r = np.roll(x[:, 0], 1, 0), np.roll(x[:, 1], -1, 0)
        x = np.stack([a * l - b * r, b * l + a * r], axis=1)
    taps = x.reshape(3, n, 2, d)[:, idx].reshape(3, d, d)
    require(
        np.linalg.norm(sum(t.T @ t for t in taps) - np.eye(d)) < 1e-12,
        "closed sublattice",
    )
    return taps


def verify(n, a, p):
    taps = blocks(n, a)
    k = n * p
    y = np.exp(-1j * n * acos(a * cos(p)))
    mat = sum(t * np.exp(-1j * k * j) for j, t in zip((-1, 0, 1), taps, strict=True))
    eig = np.linalg.eigvals(mat)
    err, gap = sorted(abs(eig - y))[:2]
    require(err < 1e-12 and gap > 1e-7, "simple projected eigenvalue")
    return [len(eig), float(err), float(gap)]


def run():
    pin = hashlib.sha256(
        (ROOT / "work/geodesic_correspondence/phasebranch/plan.txt").read_bytes()
    ).hexdigest()
    require(
        pin == "94bf21ef45f7bd1ccf7cf272b1daa5929e686c2bb45ecd05338836fa3060d758",
        "plan",
    )
    cases = []
    for P, Q in ((2, 1), (4, 3), (6, 5), (10, 3)):
        for a in (0.55, 0.8):
            for p in (0.173, 0.431):
                first, second = verify(Q, a, p), verify(P, a, p)
                require(first[0] * second[0] == 2 * P * Q, "degree price")
                # H_n(k,a)=n acos(a cos(k/n)), fixed k under parameter variation.
                den = sqrt(1 - (a * cos(p)) ** 2)
                v = a * sin(p) / den
                pp = a * cos(p) * (1 - a * a) / den**3
                # Euler coefficients of b_t and b_x respectively, b=a.
                cross = sin(p) / den**3
                spatial = v * cross + pp * cos(p) / den
                cases.append(
                    {
                        "P": P,
                        "Q": Q,
                        "a": a,
                        "p": p,
                        "first": first,
                        "second": second,
                        "v": v,
                        "curvatures": [pp / Q, pp / P],
                        "time": cross,
                        "space": spatial,
                    }
                )
    (OUT / "phase_branch.json").write_text(
        json.dumps({"plan": pin, "cases": cases}, indent=2)
    )
    print(
        len(cases),
        max(row[key][1] for row in cases for key in ("first", "second")),
        min(row[key][2] for row in cases for key in ("first", "second")),
    )


if __name__ == "__main__":
    run()
