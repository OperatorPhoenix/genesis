"""Input-only reservation for the separate Carry12 experiment."""

import json
from random import Random

from .screen import OUT


def inputs():
    rng = Random(890183)
    cases = []
    for i in range(10):
        d = 6 + 2 * (i % 6)
        left = 64 - d // 2

        def xy():
            return [rng.choice((-1, 1)) * rng.randint(5, 39) for _ in range(2)]

        cases.append(
            {
                "id": i,
                "sites": [left, left + d],
                "xy_numerators": [xy(), xy()],
                "horizon": rng.randint(20, 36),
            }
        )
    return {
        "rule": "calibrated Carry12",
        "n": 128,
        "scale_denominator": 1000,
        "units": "raw wave contrasts x,y, others zero. Calibrated U,R. Each case paired by negating both right components only.",
        "time": "initial t=0, end t=horizon inclusive",
        "cases": cases,
    }


if __name__ == "__main__":
    path = OUT / "carry_reserved_inputs.json"
    data = json.dumps(inputs(), indent=2).encode()
    if not path.exists():
        with path.open("xb") as f:
            f.write(data)
    if path.read_bytes() != data:
        raise ValueError("reservation changed")
