"""Independent complex derivative of the eight-tick relative return."""

import numpy as np
from scipy.linalg import eig

from .gap_recoil import c, require, source, step, tau, write
from .plane import OUT


def relative(x):
    a = x[:2]
    r, h, l = x[2:]
    left, right = np.roll(l, 1), np.roll(l, -1)
    s = 40 * left * right / (c + 152 * (1.2 * left - tau) * (1.2 * right - tau))
    q = (r, s, h, a, np.zeros_like(a))
    for _ in range(8):
        l = q[0]
        q = step(q)
    return np.stack([-q[3][0], -q[3][1], q[0], q[2], l])


def derivative(n):
    z = source()
    state = np.stack([z[0, :, 2], z[0, :, 3], z[0, :, 0], z[0, :, 1], z[-1, :, 0]])
    x = np.pad(state, ((0, 0), (n // 2 - 64, n // 2 - 64)), mode="edge")
    require(abs(relative(x) - x).max() < 1e-12, "base")
    jac = np.empty((x.size, x.size))
    y = x.astype(complex)
    for k in range(x.size):
        y.flat[k] += 1j * 1e-24
        jac[:, k] = relative(y).imag.ravel() * 1e24
        y.flat[k] = x.flat[k]
    return x, jac


def modes(n):
    x, jac = derivative(n)
    lam, l, r = eig(jac, left=True, right=True)
    take = np.flatnonzero((lam.real > 1 + 1e-7) & (lam.imag == 0))
    print(n, lam[take], flush=True)
    require(len(take) == 2 and not lam[take].imag.any(), "two real modes")
    idx = take[np.argsort(-lam[take].real)]
    L, R = l[:, idx].real, r[:, idx].real
    L /= np.sum(L * R, 0)
    require(abs(L.T @ R - np.eye(2)).max() < 1e-9, "dual")
    j = np.arange(n) - n // 2
    p = (x[:2] ** 2).sum(0)
    grad = np.zeros_like(x)
    grad[:2] = 2 * x[:2] * (j - j @ p / p.sum()) / p.sum()
    return lam[idx].real, L, R, grad.ravel()


def run():
    paths = np.load(OUT / "recoil_samples.npy", allow_pickle=False)
    results = []
    for n in (128, 256):
        lam, L, R, g = modes(n)
        for eps, trace in zip((0.001, 0.0005), paths[1:], strict=True):
            d = (trace - paths[0])[:, :, 128 - n // 2 : 128 + n // 2].reshape(
                len(trace), -1
            )
            coeff = d @ L
            terms = coeff * (g @ R)
            linear = d @ g

            def centroid(z):
                p = (z[:, :2] ** 2).sum(1)
                return p @ (np.arange(256) - 128) / p.sum(1)

            actual = centroid(trace) - centroid(paths[0])
            ratio = np.linalg.norm(d - coeff @ R.T, axis=1) / np.maximum(
                1e-30, np.linalg.norm(d, axis=1)
            )
            print(eps, g @ R, np.linalg.norm(L, axis=0))
            for t in (6400, 8000, 9600, 10240, 10880):
                k = t // 8
                print(
                    t,
                    actual[k],
                    linear[k],
                    terms[k],
                    ratio[k],
                    terms[k] @ lam ** (len(trace) - 1 - k),
                )
            start = 6400 // 8
            elapsed = np.arange(len(trace) - start)
            propagated = terms[start] * lam ** elapsed[:, None]
            forecast = actual[start] + (propagated - terms[start]).sum(1)
            fast = actual[start] + propagated[:, 0] - terms[start, 0]
            error = abs(forecast - actual[start:])
            rel = error[-1] / abs(actual[-1] - actual[start])
            print("forecast", n, eps, forecast[-1], fast[-1], rel, error.max())
            require(rel < 0.1 and ratio[-1] < 0.02, "late mode comparison")
            results.append(
                {
                    "n": n,
                    "eps": eps,
                    "multipliers": lam.tolist(),
                    "dual_norm": np.linalg.norm(L, axis=0).tolist(),
                    "forecast_from_6400": forecast.tolist(),
                    "fast_only": fast.tolist(),
                    "fractional_change_error": float(rel),
                    "center_weights": (g @ R).tolist(),
                    "coeff": coeff.tolist(),
                    "terms": terms.tolist(),
                    "actual": actual.tolist(),
                    "linear": linear.tolist(),
                    "residual_fraction": ratio.tolist(),
                }
            )
    write("source_response", {"results": results})


if __name__ == "__main__":
    run()
