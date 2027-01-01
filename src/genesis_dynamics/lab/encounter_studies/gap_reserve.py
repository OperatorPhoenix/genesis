"""Unopened phase-profile holdouts. Generate parameters only."""

import hashlib
import json

from .gap_mode import path, source
from .plane import OUT


def reserve():
    source()
    return {
        "candidate": hashlib.sha256(path.read_bytes()).hexdigest(),
        "n": 640,
        "ticks": 240,
        "cuts": [8, 32, 64],
        "rule": "negative product23, new128 centered at site 320, pad equilibrium",
        "launch": "rotate only normalized A(j) by angle amplitude*exp(-(j/width)^2)*cos(pi*j/period), j relative to 320. No further intervention.",
        "targets": "signed net outward normalized power each side at cuts after 240 ticks divided by initial normalized power, best 17-site window fraction",
        "cases": [
            {"id": i, "amplitude": a, "width": w, "period": p}
            for i, (a, w, p) in enumerate(
                [
                    (1.2, 3, 2),
                    (-1.2, 3, 2),
                    (2.4, 5, 3),
                    (-2.4, 5, 3),
                    (1.8, 4, 5),
                    (-1.8, 4, 5),
                    (2.8, 8, 2),
                    (-2.8, 8, 2),
                ]
            )
        ],
    }


if __name__ == "__main__":
    p = OUT / "gap_reserved.json"
    data = json.dumps(reserve(), indent=2).encode()
    if not p.exists():
        with p.open("xb") as f:
            f.write(data)
    if p.read_bytes() != data:
        raise ValueError("reservation changed")
