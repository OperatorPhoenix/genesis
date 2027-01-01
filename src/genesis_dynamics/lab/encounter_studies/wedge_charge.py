"""Finite scalar read on the existing shared graph. Every update uses native CSR."""

import numpy as np

from .allways_wedge import SH, I, J, R, U, V, build, require, wedge, write

AMP = 0.005
L = 2
AX = (0, 1, 2)
K = (
    2
    * np.pi
    * np.stack(np.meshgrid(*(np.fft.fftfreq(n) for n in SH), indexing="ij"), -1)
)
E = np.ones(8) / np.sqrt(8)
W = wedge(E, E * np.exp(1j * (K @ V.T)))
F = (1 + np.cos(K).sum(-1)) / 4
MASK = F < 1
O = (0, 0, 0)


def read(z):
    # Each oriented pair contributes its incoming positive and negative endpoints.
    q = np.zeros(SH)
    for h, (i, j) in enumerate(zip(I, J, strict=True)):
        q += (np.roll(z[..., h], V[j], AX) - np.roll(z[..., h], V[i], AX)) / 4
    return q


def replay(step, seed, target, disturb=False):
    raw = np.full((*SH, 39, 2), float(U))
    raw[..., -3:, :] += float(R) * np.array([1, -1])
    raw[..., 8:36, :] += AMP * seed[..., None] * [1, -1]
    if disturb:
        raw[0, 0, 0, 36, :] += 0.001
    frames = []
    modes = []
    for t in range(13):
        z = (raw[..., 8:36, 0] - raw[..., 8:36, 1]) / (2 * AMP)
        fourier = np.fft.fftn(z, axes=AX)
        modes.append(fourier)
        spatial = read(z)
        qp = 2 * (W.conj() * fourier).sum(-1)
        require(
            abs(qp - np.fft.fftn(spatial)).max() < 1e-12 and raw.min() > 0,
            "local charge vs Fourier",
        )
        err = float(abs(spatial - target).max())
        if not disturb:
            require(err < 1e-11, "charge")
        frames.append(
            {
                "t": t,
                "q_error": err,
                "spectral_error": float(abs(qp - np.fft.fftn(target)).max()),
                "q_axis": spatial[:, 0, 0].tolist(),
                "norm": float(np.linalg.norm(z)),
                "change": float(np.linalg.norm(z - seed)),
                "mean": float(abs(raw.mean(-1) - float(U)).max()),
                "low": float(raw.min()),
            }
        )
        if t < 12:
            raw = step.step(raw.ravel()).reshape(raw.shape)
    return frames, np.array(modes)


def main():
    step, audit = build()
    runs = {}
    for i, name in enumerate("xyz"):
        z = np.zeros((*SH, 28))
        z[O] = wedge(E, (np.eye(8)[2 * i] - np.eye(8)[2 * i + 1]) / np.sqrt(2))
        q = np.zeros(SH)
        q[tuple(V[2 * i])] = 0.5
        q[tuple(V[2 * i + 1])] = -0.5
        require(abs(np.fft.fftn(q) + 1j * np.sin(K[..., i])).max() < 1e-14, "axis sign")
        runs[name], _ = replay(step, z, q)
    string = np.zeros_like(z)
    string[:L, 0, 0] = np.sqrt(2) * wedge(E, np.eye(8)[0] - np.eye(8)[6])
    target = np.zeros(SH)
    target[L, 0, 0] = 1
    target[O] = -1
    minimum = np.zeros_like(W)
    minimum[MASK] = (
        W[MASK] * (np.fft.fftn(target)[MASK] / (2 * (1 - F[MASK] ** 2)))[:, None]
    )
    field = np.fft.ifftn(minimum, axes=AX)
    require(abs(field.imag).max() < 1e-14, "real minimum")
    field = field.real
    runs["string"], hist = replay(step, string, target)
    runs["minimum"], _ = replay(step, field, target)
    runs["mean_edit"], _ = replay(step, string, target, True)
    require(
        max(v["change"] for v in runs["minimum"]) < 1e-10
        and runs["mean_edit"][1]["q_error"] > 1e-6,
        "stationary and control",
    )
    # On moving modes the product of the two signed quadratic factors vanishes.
    # At either flat sign its value is 4(1-f²), so inversion isolates both.
    a = hist[:, MASK] - minimum[MASK]
    d = 4 * (1 - F[MASK, None] ** 2)
    flat = (a[4:] + (d - 2) * a[2:-2] + a[:-4]) / d
    residual = float(abs(flat).max())
    dc = hist[:, 0, 0, 0]
    powers = [
        float(np.linalg.norm((dc[0] + s * dc[1]) / 2) ** 2 / np.prod(SH))
        for s in [1, -1]
    ]
    require(residual < 1e-10 and abs(dc[2:] - dc[:-2]).max() < 1e-10, "flat content")
    require(abs((field * (string - field)).sum()) < 1e-12, "orthogonal minimum")
    print(audit["sha"], powers, residual)
    for name, frames in runs.items():
        print(
            name,
            frames[0]["norm"],
            max(v["q_error"] for v in frames),
            max(v["spectral_error"] for v in frames),
            max(v["change"] for v in frames),
            frames[1]["q_axis"],
        )
    write(
        "wedge_charge",
        dict(
            **audit,
            amp=AMP,
            L=L,
            shape=SH,
            dc_plus_minus_stock=powers,
            other_flat_sup=residual,
            runs=runs,
            scope="All reads, norms and changes divided by amp. Stocks divided by amp squared. Periodic 5 cubed, x string slots 0 and 6. Mean edit adds .001 to both first reference rails at origin only at launch.",
        ),
    )


if __name__ == "__main__":
    main()
