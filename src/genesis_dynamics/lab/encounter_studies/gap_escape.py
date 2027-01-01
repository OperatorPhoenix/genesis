"""Do phase cuts cause dispersion or relocate a concentrated fraction?"""

import numpy as np

from .gap_mode import expected, fixed, require, rule, source, wave, write


def run():
    n = 1024
    z = np.zeros((8, n, 4))
    z[:, :, 0] = fixed(0)[1]
    z[:, 448:576] = source()
    csr, st = rule(n, "base")
    original = expected(z, 0)
    logs = []
    for seed in range(4):
        v = original.copy()
        mask = np.random.default_rng(seed).integers(2, size=512).astype(bool)
        i = np.flatnonzero(mask) + 256
        v[i, 4:8] = v[i][:, [5, 4, 7, 6]]
        require(
            np.array_equal(
                (wave(original[:, :8]) ** 2).sum(0), (wave(v[:, :8]) ** 2).sum(0)
            ),
            "same powers",
        )
        rows = []
        for t in range(433):
            require(v[:, :22].min() > 0, "rails")
            if t % 8 == 0:
                p = (wave(v[:, :8]) ** 2).sum(0)
                p /= p.sum()
                window = np.convolve(p, np.ones(17), "valid")
                anchor = int(window.argmax()) + 8
                first = window[anchor - 8]
                second = window.copy()
                second[max(0, anchor - 24) : anchor + 9] = 0
                other = int(second.argmax()) + 8
                rows.append(
                    [
                        t,
                        anchor - 512,
                        float(first),
                        other - 512,
                        float(second.max()),
                        float(p[504:521].sum()),
                        float(p.max()),
                    ]
                )
            if t < 432:
                v = st.step(v.ravel()).reshape(v.shape)
        print(seed, rows[26], rows[-1], flush=True)
        logs.append(rows)
    write("gap_escape", {"csr": csr.csr_sha256, "logs": logs})


if __name__ == "__main__":
    run()
