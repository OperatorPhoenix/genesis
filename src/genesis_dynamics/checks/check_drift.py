"""Independent GENESIS sign quotient and transported-polarization checks.

Run directly with python -B -O tools/atlas_tools/_check_geodesic_drift.py.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

import numpy as np

from genesis_dynamics.lab import carrier, momentum, polarization
from genesis_dynamics.lab.runtime import require


def verify_quotient():
    successors = momentum.finite()
    path = (Path(__file__).resolve().parents[1] / "_lean/DriftLaws.lean")
    text = path.read_text(encoding="utf8")
    row = text.split("def terms ", 1)[1].split("def signal ", 1)[0]
    rows = re.findall(r"\| (true|false), (\d) => \(([^,]+), ([^)]+)\)", row)
    require(len(rows) == 8, "expected two banks of four signed rows")
    for shell, channel, p, q in rows:
        expected = momentum.DATA["shells"][int(shell == 'true')][int(channel)]
        terms = []
        for expr in (p, q):
            factors = [4*int(v == "v") + int(i) for v, i in re.findall(r"([uv]) (\d)", expr)]
            terms.append([-1 if expr.startswith("-") else 1, factors])
        require(terms == expected, "Lean/native stencil mismatch")

    # The quotient uses centered offsets, whereas the native reader sets
    # each cycle's first phase to zero. The difference must be constant.
    records = re.findall(r"⟨(\d+),(-?\d+),(-?\d+),(\d+)⟩",
                         text.split("def entry ", 1)[1].split("def valid ", 1)[0])
    require(len(records) == len(successors) == 136, "recurrent cardinality")
    offsets = {}
    for m, record in zip(sorted(successors), records):
        nxt, p, chi, index = map(int, record)
        cycle, _, speed, phase = momentum.META[m]
        require((nxt, p, index) == (successors[m], speed*57, cycle), "transition record")
        delta = Q(chi, 57) - phase
        require(offsets.setdefault(index, delta) == delta, "nonconstant phase difference")

    jumps = {m: momentum.read(momentum.seed(m))["j"] for m in successors}
    words = {}
    for m in successors:
        state = m
        word = []
        for _ in range(7):
            word.append(jumps[state])
            state = successors[state]
        words[m] = tuple(word)
    classes = [len({w[:k] for w in words.values()}) for k in range(1, 8)]
    require(classes == [3, 5, 9, 17, 33, 65, 65], "word refinement")
    counts = Counter(w[:6] for w in words.values())
    require(all(counts[w] == 2 for w in product((-1, 1), repeat=6)), "binary words")
    require(counts[(0,)*6] == 8, "zero word")
    require(words[11][:5] == words[64][:5] and words[11][5] != words[64][5], "short history")

    incident = text.split("def incident :", 1)[1].split("def labels", 1)[0]
    pins = [tuple(map(int, m)) for m in re.findall(r"\((\d+),(\d+)\)", incident)]
    rows = momentum.collisions()
    require(pins == [(r["pair"]["left"], r["pair"]["right"]) for r in rows], "rank pins")

    _, st = momentum.build(33)
    amplitudes = []
    for name, target, shift in (("pulse", 161, 2), ("negative", 149, -2)):
        z = momentum.seed(7, stimulus=name)
        for _ in range(5):
            z = st.step(z.ravel()).reshape(z.shape)
        r = momentum.read(z)
        require(r and (r["mask"], r["x"]) == (target, 5+shift), "flank swap")
        amplitudes.append(abs(z).max())
    require(abs(amplitudes[0] - amplitudes[1]) < 1e-14, "amplitude mismatch")
    print(f"Recurrent masks {len(records)}, histories {classes}, extinction controls {len(rows)}")


def verify_transfer():
    """Track absolute positions on a ring large enough for three free steps."""
    _, st = momentum.build(13)
    paths = {}
    branches = {}
    for m in range(256):
        z = momentum.seed(m, 13, x=5)
        log = []
        for _ in range(3):
            z = st.step(z.ravel()).reshape(13, 4)
            signs = np.sign(z).astype(np.int8)
            np.testing.assert_allclose(z, momentum.AMP * signs, atol=1e-13, rtol=0)
            log.append((signs[5:7].tobytes(), np.delete(signs, [5, 6], 0).tobytes()))
        paths[m] = log
        p, q = ((m & k).bit_count() % 2 for k in (189, 219))
        inside, outside = (np.frombuffer(buf, np.int8).reshape(-1, 4) for buf in log[0])
        require(np.all(abs(inside) == np.array([[1-q], [1-p]])), "interior parity")
        require(np.all(abs(outside[[4, 5]]) == np.array([[p], [q]])), "exterior parity")
        branches.setdefault((p, q), []).append(log[0])
    for (p, q), pairs in branches.items():
        sizes = len(pairs), len(set(pairs)), *(len(set(col)) for col in zip(*pairs))
        expected = (64, 64, 8, 8) if p != q else (64, 16, 1, 16) if p else (64, 16, 16, 1)
        require(sizes == expected, "transfer dimensions")
    counts = Counter()
    for m, i in product(paths, range(8)):
        n = m ^ (1 << i)
        if m < n:
            require(paths[m][0][1] != paths[n][0][1], "silent single flip")
            counts[next((t for t, (a, b) in enumerate(zip(paths[m], paths[n]), 1)
                         if a == b), 0)] += 1
    require(counts == {0: 896, 3: 128}, "first merger by tick three")
    require(paths[34][1] != paths[35][1] and paths[34][2] == paths[35][2], "late merge")
    require(paths[35][0][0] != paths[59][0][0] and paths[35][0][1] == paths[59][0][1]
            and paths[35][1:] == paths[59][1:], "two-bit silent merge")
    print("Exterior transfer PASS for 256 masks, 1024 single flips, 128 tick-three mergers")


def verify_shunt():
    """Check the stronger one-step floor. No iteration assumption."""
    from genesis_dynamics.lab import search

    _, st = search.medium((2, 2, 8, 0, 1, 2), 33)
    e = Q(1, 100)
    lower = (16 * Q(1, 2)**3 - 48 * e) / (Q(16, 11) + 64 + 17) - Q(1, 2**20)
    require(lower > e, "insufficient analytical margin")
    rng = np.random.default_rng(19424)
    for cycle, shifts, _ in momentum.DATA["cycles"]:
        for j, mask in enumerate(cycle):
            z = rng.choice([-1., 1.], (33, 7))
            z[:, :4] *= float(e)
            z[15:17, :4] = np.sign(momentum.seed(mask, x=15)[15:17]) * rng.uniform(.5, 1, (2, 4))
            nxt = cycle[(j+1) % len(cycle)]
            x = 15 + shifts[j]
            orientation = np.sign(momentum.seed(nxt, x=x)[x:x+2])
            output = st.step(z.ravel()).reshape(z.shape)
            require(np.all(orientation * output[x:x+2, :4] >= float(lower)), "shunt floor")
    print("E14 one-step floor PASS")


def verify_carriers():
    _, st = carrier.build()
    require(not st.step(carrier.seed(aligned=True).ravel()).any(), "aligned control")
    for n, side, phase in product((12, 13), (-1, 1), range(4)):
        for d, e in ((-.12, 0), (.12, 0), (0, -2e-7), (0, 2e-7)):
            carrier.experiment(n, side, phase, d, e, ticks=32)
    _, st = polarization.build()
    z = polarization.seed()
    for _ in range(8):
        p = polarization.read(z)
        require(p is not None, "positive retention patch")
        z = st.step(z.ravel()).reshape(z.shape)
        np.testing.assert_allclose(z[[4, 6, 5], [0, 1, 2]], p["next"], atol=1e-13, rtol=0)
    print("Carrier and synchronized breather replay PASS")


if __name__ == "__main__":
    verify_quotient()
    verify_transfer()
    verify_shunt()
    verify_carriers()
