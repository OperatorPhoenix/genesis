"""Native flux comparisons and scope controls for the return screen."""

import json

import numpy as np

from .carry_blind import OUT, F, R, U, build, native, pack, read, require, write
from .carry_focus import preimage
from .trapping import free_reference, screen


def sample(st, z):
    n = z.shape[1]
    q = np.array(pack([U] * n, [R] * n, *z), float)
    d, f = [], []
    for _ in range(49):
        a = read(q)
        q = st.step(q)
        require(q.min() > 0, "positive")
        h, j = native(a, read(q))
        d.append(h)
        f.append(j)
    return np.stack(d), np.stack(f[:-1])


def run():
    ref = json.loads((OUT / "carry_focus.json").read_text())
    z = preimage()
    k = F(ref["k"])
    j = np.stack((-z[1], z[0]))
    matched = (z + k * j).astype(float) / np.hypot(1, float(k))
    _, st = build(160)
    opts = {"rule": "carry12", "clock": "tick"}
    results = {}
    for name, x in [
        ("focus", z),
        ("matched", matched),
        ("plus", (z + j).astype(float) / np.sqrt(2)),
        ("minus", (z - j).astype(float) / np.sqrt(2)),
    ]:
        d, f = sample(st, np.pad(x, ((0, 0), (16, 16))))
        observed = screen(d[:, 1:], f[:, 1:], **opts)
        N, E, P = d[0].sum(1)
        theory = free_reference(N, E, P, compatible=True)
        variance = (d[:, 1] @ np.arange(160) ** 2) / E - (
            d[:, 1] @ (np.arange(160) - 80) / E + 80
        ) ** 2
        curvature = (variance[0] + variance[-1] - 2 * variance[24]) / (2 * 24**2)
        require(
            observed["status"] == "reject"
            and abs(observed["mean"] - theory["G"]) < 1e-16
            and abs(curvature - theory["release_coefficient"]) < 1e-12,
            "free",
        )
        results[name] = {
            "observed": observed,
            "free": theory,
            "curvature": float(curvature),
        }
        print(name, observed, theory, curvature)
        if name == "focus":
            require(
                abs(variance[0] - variance[-1]) < 1e-10
                and abs(d[0, 1:] - d[-1, 1:]).max() > 1e-6,
                "width false positive",
            )
            for idx in (0, 1):
                result = (
                    screen(
                        np.roll(d[:, 1:], 80, axis=2),
                        np.roll(f[:, 1:], 80, axis=2),
                        **opts,
                    )
                    if idx == 0
                    else screen(d[:, 1:], np.zeros_like(f[:, 1:]), **opts)
                )
                require(result["status"] == "missing", "missing")
                results[("seam", "broken")[idx]] = result
    write("trap_checks", results)


if __name__ == "__main__":
    run()
