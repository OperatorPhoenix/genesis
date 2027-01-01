"""Only the nine field readings and family labels leave this blind screen."""

import hashlib
import json
import secrets
from itertools import combinations

import numpy as np

from .joint_turn import J, launch, require, rule, wave
from .plane import OUT

LOCK = OUT.parent / "engine" / "sign_port_order.json"
EVEN = (abs(J) <= 8) & (J % 2 == 0)


def cases():
    if not LOCK.exists():
        random = secrets.SystemRandom()
        codes = iter(random.sample([x for x in range(256) if x not in (0, 85)], 12))
        items = []
        for family in ("flat", "ramp"):
            for code in [0, 85] + [next(codes) for _ in range(6)]:
                items.append([secrets.token_hex(6), family, code])
        with LOCK.open("x") as f:
            json.dump(sorted(items), f)
    items = json.loads(LOCK.read_text())
    require(len({k for k, _, _ in items}) == len(items) == 16, "identity")
    for key, family, code in items:
        signs = np.array([1] + [1 - 2 * ((code >> i) & 1) for i in range(8)])
        z = np.zeros((2, len(J)))
        z[0, abs(J) <= 9] = 0.1
        z[0, EVEN] = signs * (0.1 if family == "flat" else 0.08 + 0.005 * np.arange(9))
        yield key, family, signs, z


def run():
    _, st = rule(len(J), "base")
    rows = []
    for family in ("flat", "ramp"):
        histories = []
        for key, label, signs, z in cases():
            if label != family:
                continue
            _, v = launch(z)
            h = []
            for t in range(8):
                require(v[:, :22].min() > 0, "rails")
                h.append(v[:, 22].copy())
                if t == 1:
                    require(abs(wave(v[:, 8:16]) - z).max() < 1e-14, "B1")
                if t < 7:
                    v = st.step(v.ravel()).reshape(v.shape)
            histories.append(np.array(h))
            rows.append({"id": key, "family": family, "h": h[-1][EVEN].tolist()})
        require(len(histories) == 8, "family")
        pre = max(abs(a[:7] - b[:7]).max() for a, b in combinations(histories, 2))
        gap = min(
            abs(a[-1, EVEN] - b[-1, EVEN]).max() for a, b in combinations(histories, 2)
        )
        require(pre < 1e-12 and gap > 1e-12, "first split")
        print(family, pre, gap)
    raw = json.dumps({"rows": rows}, allow_nan=False).encode()
    path = OUT / "sign_port_inputs.json"
    if path.exists():
        require(path.read_bytes() == raw, "input lock")
    else:
        path.write_bytes(raw)
    print(hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    run()
