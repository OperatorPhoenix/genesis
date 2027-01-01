"""Independent sparse arrival paths and a matched parity read on the same circuit."""

import numpy as np

from .carrier_renewal import r, setup, shape
from .wavework import R, U, contrast, energy, put, require, write

x, y, z = np.indices(shape)


def run(g, step, name, a, N):
    base = np.full((*shape, g.n), U)
    base[..., :8] += R * np.array([1, -1] * 4)
    state = np.zeros((*shape, 6))
    state[..., 0], state[..., 1] = a.real, a.imag
    put(base, g.banks[0], state)
    raw = base.ravel()
    w = a.copy()
    old = 0 * a
    rows = []
    peak = 0.0
    for n in range(N + 1):
        b = contrast(raw.reshape(base.shape), g.banks[0], 6)
        v = b[..., 0] + 1j * b[..., 1]
        peak = max(
            peak,
            np.max(abs(v - w)),
            np.max(abs(b[..., 2])),
            np.max(abs(b[..., 3] + 1j * b[..., 4] - old)),
        )

        def parts(t):
            return [float(t.real / r), float(t.imag / r)]

        rows.append(
            [
                n,
                parts(v[0, 0, 0]),
                parts(v[0, 0, 1]),
                *[parts(v[i, 0, j] / 8) for i, j in [(1, 1), (-1, 1), (0, 2), (0, 0)]],
                energy(b)["total"],
            ]
        )
        if n == N:
            break
        for _ in range(5):
            raw = step.step(raw)
        w, old = sum(np.roll(w, d, i) for d in (-1, 1) for i in (0, 2)) / 8 - old, w
    require(peak < 1e-10, "native vs bipartite recurrence")
    return {"name": name, "peak": peak, "records": rows}


def main():
    g, step, info = setup()
    routes = []
    for a, b, c, d in ((1, 1, -1, -1), (1, -1, -1, 1), (1, 1, 1, 1), (1, 1, 0, 0)):
        pat = np.zeros((8, 4))
        pat[1, 0], pat[-1, 0], pat[2, 1], pat[-2, 1] = a, b, c, d
        item = run(g, step, [a, b, c, d], r * (-1.0) ** y * pat[x, z], 6)
        h = item["records"]
        expected = np.array([a + c, b + d, 0, a + b]) / 64
        require(
            np.allclose(np.array(h[1][3:7])[:, 0], expected, rtol=0, atol=1e-12)
            and abs(h[2][2][0] - sum(expected)) < 1e-12,
            "sparse paths",
        )
        routes.append(item)
        print(item["name"], h[1][3:7], h[2][2])
    phases = []
    spectra = []
    n = np.arange(65)
    angle = np.arccos(0.25)
    for gamma in (1, -1, 1j):
        a = (
            r
            * (-1.0) ** y
            * (
                (1 + gamma) * ((x % 2 == 0) & (z % 2 == 0))
                + (1 - gamma) * ((x % 2 == 1) & (z % 2 == 1))
            )
        )
        spectra.append(abs(np.fft.fftn(a)))
        item = run(g, step, str(gamma), a, 64)
        read = np.array([p[1:3] for p in item["records"]])
        obs = read[..., 0] + 1j * read[..., 1]
        target = np.zeros_like(obs)
        target[n % 2 == 0, 0] = np.sin((n[::2] + 1) * angle) / np.sin(angle) + gamma * (
            -1.0
        ) ** (n[::2] // 2)
        target[n % 2 == 1, 1] = np.sin((n[1::2] + 1) * angle) / np.sin(angle)
        item["scaled_error"] = np.max(abs(obs - target))
        require(item["scaled_error"] < 1e-10, "stored pair formula")
        print(gamma, item["scaled_error"], item["peak"])
        phases.append(item)
    require(
        np.max(abs(np.array(spectra) - spectra[0])) < 1e-12, "equal Fourier magnitudes"
    )
    write(
        "carrier_paths",
        {
            "graph": info,
            "shape": shape,
            "r": r,
            "routes": routes,
            "phases": phases,
            "columns": [
                "section",
                "relay",
                "receiver",
                "x+",
                "x-",
                "z+",
                "z-",
                "energy",
            ],
            "scope": "Native 112-coordinate periodic lift. Complex pairs divided by r. Last four amplitudes are signed contributions to next receiver sample before lag subtraction. Route names give launch weights at (1,0),(-1,0),(2,1),(-2,1) in x,z with y sign. Phase names give gamma on even-even and odd-odd parities at 1+gamma,1-gamma. All lags and scalar zero.",
        },
    )


if __name__ == "__main__":
    main()
