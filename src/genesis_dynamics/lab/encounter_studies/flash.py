"""Single-flash current comparison. Native steps and rational normalized jump."""

import numpy as np

from .product import F, flow_pair, transport
from .timing import fixed
from .two_bank import OUT, C, T, build, encode, pack, require, wave, write

N = 512
O = N // 2
u, r, v, s = fixed(0)
radius = float(np.sqrt(float(T * (C + 32 * u * u) / (16 * r * r))))


def prediction(probe):
    a = np.full((2, 9), F(0), object)
    a[:, 4] = [F(101, 100) * F(i, 5) for i in (-3, 4)]
    a[:, 3] = [F(1, 25), F(probe, 25)]
    b = transport(a)
    d = b.copy()
    h = T * F(201, 10000)
    co, si = (1 - h * h) / (1 + h * h), 2 * h / (1 + h * h)
    d[:, 4] = [[co, -si], [si, co]] @ b[:, 4]

    def ep(z):
        return np.array([sum(q[0]) for q in flow_pair(z, transport(z))[:2]])

    return ep(d) - ep(b)


def totals(a, b):
    l = np.roll(a, 1, axis=1)
    right = np.roll(a, -1, axis=1)
    vel = b - 0.3 * (l + right)
    dx = 0.3 * (right - l)
    return np.array(
        [0.5 * np.sum(vel**2 + dx**2 + 0.64 * a**2), -np.sum(vel * dx), np.sum(a * a)]
    )


def trial(step, lam):
    ones = np.ones(N)
    zero = np.zeros(N)
    x, y = zero.copy(), zero.copy()
    x[O], y[O] = -0.6 * lam, 0.8 * lam
    x[O - 1], y[O - 1] = 0.04, -0.04
    z = pack(
        encode(u * ones, r * ones, r * radius * x, r * radius * y),
        encode(v * ones, s * ones, zero, zero),
        zero,
    )
    base = z[:, [0, 1, 8, 9]].copy()
    bg = []
    hit = []
    flow = []
    old = None
    minrail = 1.0
    for t in range(501):
        minrail = min(minrail, float(z[:, :22].min()))
        bg.append(float(abs(z[:, [0, 1, 8, 9]] - base).max()))
        if z[:, 22].any():
            hit.append([t, int(np.count_nonzero(z[:, 22])), float(z[O, 22])])
        if t % 2 == 0:
            a = wave(z[:, :8]) / radius
            if t == 2:
                tip = a[:, O].copy()
            if old is not None:
                flow.append(totals(old, a))
            if t >= 2:
                old = a
        if t < 500:
            z = step.step(z.ravel()).reshape(z.shape)
    print(lam, hit[:5], len(hit), max(bg), bg[-1], minrail, flush=True)
    require(len(hit) == int(lam > 1) and minrail > 0 and bg[-1] < 1e-13, "background")
    if hit:
        require(
            hit[0][:2] == [1, 1] and abs(hit[0][2] - float(T) * (lam**2 - 1)) < 1e-15,
            "flash",
        )
    return {
        "hit": hit,
        "bg": bg,
        "tip": tip.tolist(),
        "minimum": minrail,
        "flow": np.array(flow).tolist(),
    }


def backwards():
    logs = []
    for x in (-0.6, 0.6):
        for y in (-0.04, 0.04):
            z = np.zeros(N, complex)
            z[O] = 1.01 * (x + 0.8j)
            z[O - 1] = 0.04 + 1j * y
            peaks = []
            for _ in range(250):
                prev = z
                w = z * (0.6 - 0.8j)
                z = np.roll(w.real, -1) + 1j * np.roll(w.imag, 1)
                require(
                    abs(
                        transport(np.stack((z.real, z.imag)))
                        - np.stack((prev.real, prev.imag))
                    ).max()
                    < 1e-14,
                    "inverse",
                )
                peaks.append(float(abs(z).max()))
            require(max(peaks) < 0.97 if x < 0 else peaks[0] > 1, "past threshold")
            logs.append({"x": x, "y": y, "peaks": peaks})
    return logs


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    predicted = prediction(-1)
    print(radius, predicted.astype(float), prediction(0).astype(float), flush=True)
    data = {
        "radius": radius,
        "backward_free": backwards(),
        "reference": [u, r, v, s],
        "predicted": list(map(str, predicted)),
        "x_only": list(map(str, prediction(0))),
    }
    for angle in (True, False):
        csr, st = build(N, angle=angle)
        key = "active" if angle else "cut"
        data[key] = {
            "csr": csr.csr_sha256,
            "above": trial(st, 1.01),
            "below": trial(st, 0.99),
        }
    require(prediction(0)[0] == 0 and predicted[0] > 0 > predicted[1], "probe sign")
    for level in ("above", "below"):
        a, b = (data[name][level] for name in ("active", "cut"))
        delta = np.array(a["flow"]) - np.array(b["flow"])
        turn = np.angle(complex(*a["tip"]) / complex(*b["tip"]))
        if level == "above":
            require(abs(turn - 2 * np.arctan(float(T) * 0.0201)) < 1e-11, "rotation")
            require(
                abs(delta - np.r_[predicted.astype(float), 0]).max() < 1e-12, "current"
            )
        else:
            require(not delta.any() and turn == 0, "subthreshold")
        print(level, turn, delta[0], delta[-1], delta.min(0), delta.max(0))
        data[level] = {
            "turn": float(turn),
            "first": delta[0].tolist(),
            "last": delta[-1].tolist(),
            "low": delta.min(0).tolist(),
            "high": delta.max(0).tolist(),
        }
    write("flash", data)


if __name__ == "__main__":
    run()
