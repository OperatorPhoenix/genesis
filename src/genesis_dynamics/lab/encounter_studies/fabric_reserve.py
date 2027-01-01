"""Input-only reservation. This module has no dynamics or outcome reader."""

import json
from pathlib import Path

from .screen import OUT


def reserve():
    from random import Random

    rng = Random(825907)
    cases = []
    for i in range(24):
        # Two diagonal travelers and a single localized disturbance off the axis.
        x, y = 2 * rng.randint(-10, 10), 2 * rng.randint(-8, 8)
        sites = [[x, y], [x + 2 * rng.randint(7, 13) + 1, y + 2 * rng.randint(-4, 4)]]
        pin = [x + 2 * rng.randint(3, 6), y + rng.randint(5, 14)]
        cases.append(
            {
                "id": i,
                "anchors": sites,
                "pin": pin,
                "amplitude_seed": rng.getrandbits(32),
            }
        )
    return {
        "launch": "++++---- product vacuum. Flip spacing-two 2 by 2 squares at both lower-left anchors and one pin. No subsequent edits.",
        "cases": cases,
        "horizon": 24,
    }


if __name__ == "__main__":
    data = json.dumps(reserve(), indent=2)
    path = Path(OUT) / "fabric_reserved_inputs.json"
    if path.exists():
        if path.read_text() != data:
            raise ValueError("reservation changed")
    else:
        with path.open("x") as f:
            f.write(data)
