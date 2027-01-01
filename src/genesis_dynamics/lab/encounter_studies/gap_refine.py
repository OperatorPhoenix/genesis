"""Check an antiperiodic launch with the unscaled receiver leak retained."""

import numpy as np

from .gap_mode import C, T, expected, require, rule, source, write


def residual(q):
    c, tau = float(C), float(T)
    r, h, x, y = q.transpose(2, 0, 1)
    u = 1.2 * r - tau
    neighbor = lambda z: np.roll(z, 1, 1) + np.roll(z, -1, 1)
    pair = lambda z: np.roll(z, 1, 1) * np.roll(z, -1, 1)
    s = np.roll(40 * pair(r) / (c + 152 * pair(u)), 1, 0)
    v = 1.2 * s - tau
    adj = neighbor(h)
    h1 = np.maximum(
        0, (adj + 16 * r * r * (x * x + y * y)) / (c + adj + 32 * u * u) - tau
    )
    rs = 10 * s * (1 + h * h) / (c + 50 * v * (1 + h * h) + 40 * v * h)
    wave = (0.6 + 0.8j) * (np.roll(x, 1, 1) + 1j * np.roll(y, -1, 1))
    signal = np.roll(wave, 1, 0)
    signal[0] *= -1
    turned = signal * (1 - 1j * h) / (1 + 1j * h)
    target = np.roll(q, -1, 0)
    target[-1, :, 2:] *= -1
    return target - np.stack([rs, h1, turned.real, turned.imag], axis=2)


def run():
    z = source()
    defect = abs(residual(z)).max()
    mirror = z[:4, (-np.arange(128)) % 128]
    reflected = np.stack(
        [mirror[:, :, 0], mirror[:, :, 1], -mirror[:, :, 3], mirror[:, :, 2]], axis=2
    )
    symmetry = abs(z[4:] - reflected).max()
    require(max(defect, symmetry) < 1e-14, "candidate")
    csr, st = rule(128, "base")
    start = expected(z, 0)
    state = start.copy()
    checks = []
    for i in range(1, 17):
        state = st.step(state.ravel()).reshape(state.shape)
        err = float(abs(state - expected(z, i)).max())
        checks.append(err)
        require(state[:, :22].min() > 0 and err < 1e-13, "active")
        if i in (8, 16):
            flip = start.copy()
            if i == 8:
                for idx in [4, 6, 12, 14, 18, 20]:
                    flip[:, [idx, idx + 1]] = flip[:, [idx + 1, idx]]
            require(abs(flip - state).max() < 1e-13, "full state")
    print(defect, symmetry, checks[7], checks[-1])
    write(
        "gap_check",
        {
            "csr": csr.csr_sha256,
            "defect": float(defect),
            "mirror": float(symmetry),
            "ticks": checks,
        },
    )


if __name__ == "__main__":
    run()
