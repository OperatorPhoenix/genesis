"""Two timing classes on the same native negative clock. Interventions labeled separately."""

import numpy as np

from .gap_probe import inject
from .gap_release import require, rule, start, wave, write
from .velocity_bound import apply

N = 960
J = np.arange(N) - N // 2
CUT = 169
END = 361


def packet(center, radius):
    s = J - center
    z = np.zeros((N, 2))
    k = abs(s) < radius
    z[k, 0] = (
        np.cos(np.pi * s[k] / (2 * radius)) ** 4 * np.array([1, 0, -1, 0])[s[k] % 4]
    )
    w = apply(z, 0.6, "filter").T
    return w / np.max(abs(w))


def observe(v, t):
    a, b = wave(v[:, :8]), wave(v[:, 8:16])
    z, src = (a, b) if t % 2 else (b, a)
    reader = (J - (t // 2)) % 2 == 0
    return np.stack([*(z * reader), *(z * ~reader), *src, v[:, 22]])


def propagate(st, v, t0, end):
    frames = []
    for t in range(t0, end + 1):
        if t > t0:
            v = st.step(v.ravel()).reshape(v.shape)
        require(v[:, :22].min() > 0, "guard")
        if t == CUT:
            cut = v.copy()
        if t:
            frames.append(observe(v, t))
    return cut, np.array(frames)


def compare(x, y):
    p, q = x[:, :2], y[:, :2]
    norm = np.sum(q[0] ** 2)
    delta = (p**2 - q**2).sum(1)
    local = abs(J) <= 8
    return np.stack(
        [
            np.sqrt(((p - q) ** 2).sum((1, 2)) / norm),
            abs(delta).sum(1) / (2 * norm),
            delta[:, J > 8].sum(1) / norm,
            abs(x[:, 4:6, local] - y[:, 4:6, local]).max((1, 2)),
            abs(x[:, 6, local] - y[:, 6, local]).max(1),
        ],
        axis=1,
    )


def run():
    csr, st = rule(N, "base")
    left = packet(-25, 20) * 0.004
    right = np.stack([-left[1, (-J + N // 2) % N], left[0, (-J + N // 2) % N]])
    reader = packet(-82, 18) * 0.0005
    rows = {}
    cuts = {}
    for label, w in (
        ("blank", 0),
        ("L", left),
        ("R", right),
        ("-L", -left),
        ("-R", -right),
    ):
        v = start(N)
        inject(v, reader + w, 1.0)
        cuts[label], x = propagate(st, v, 0, END)
        if label == "blank":
            ref = x
        if label == "L":
            saved = x
        if label == "R":
            other = x
        d = compare(x, ref)
        tail = (x[CUT - 1 :, 2:4, abs(J) <= 8] ** 2).sum((1, 2)) / np.sum(left**2)
        print(label, d[CUT - 1], d[-1], tail[0], tail.max(), flush=True)
        rows[label] = {"data": d.tolist(), "tail": tail.tolist()}
        if label != "blank":
            require(
                abs(x[0, :2] - reader).max() < 1e-14
                and abs(x[0, 2:4] - w).max() < 1e-14,
                "class",
            )
            if label.startswith("-"):
                rows[label]["sign"] = (
                    compare(x, saved if label == "-L" else other).max(0).tolist()
                )
    rows["LR"] = {"data": compare(saved, other).tolist()}
    diagnostics(st, cuts, ref, saved, other, rows)
    write("gap_reader", {"csr": csr.csr_sha256, "cut": CUT, "rows": rows})


def diagnostics(st, cuts, ref, saved, other, rows):
    require(CUT % 2 == 1, "A reader")
    rmask = (J - CUT // 2) % 2 == 0
    base = cuts["blank"]
    for label, actual in (("L", saved), ("R", other)):
        raw = cuts[label]
        z = wave(raw[:, :8])
        blank = wave(base[:, :8])
        for mode in ("erase", "writer", "source", "medium"):
            v = (raw if mode in ("erase", "medium") else base).copy()
            a = z.copy()
            if mode != "writer":
                a[:, ~rmask] = 0
            else:
                a[:, rmask] = blank[:, rmask]
            replace(v, 0, a)
            b = wave((base if mode in ("writer", "medium") else raw)[:, 8:16])
            replace(v, 8, b)
            _, x = propagate(st, v, CUT, END)
            d = compare(x, ref[CUT - 1 :])
            loss = compare(x, actual[CUT - 1 :])
            print(label, mode, d[-1, :3], loss[-1, :2], flush=True)
            rows[label + mode] = {"data": d.tolist(), "loss": loss.tolist()}


def replace(v, i, a):
    u = (v[:, i] + v[:, i + 1]) / 2
    r = (v[:, i] - v[:, i + 1]) / 2
    x, y = a * r
    pairs = np.column_stack([u + x, u - x, u + y, u - y])
    v[:, i + 4 : i + 8] = pairs
    if i:
        v[:, 18:22] = pairs


if __name__ == "__main__":
    run()
