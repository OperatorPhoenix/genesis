"""Negative Product23. Distinguish first return through a link from net escape."""

import numpy as np

from .gap_recoil import c, materialize, require, rule, tau, wave, write


def run():
    n = 48
    _, st = rule(n, "base")

    def step(z):
        out = st.step(z.ravel()).reshape(z.shape)
        require(out[:, :22].min() > 0, "rail")
        return out

    def read(z):
        return wave(z[:, :8])

    rows = []
    for direction in (1, -1):
        o = n // 2
        for field in (0.0, 0.1):
            H = max(0, field / (c + field + 32 * (1.2 * 0.14 - tau) ** 2) - tau)
            coeff = (0.8 * (1 - H**2) - 1.2 * H) / (1 + H**2)
            for mixed in (False, True):
                a = np.zeros((2, n))
                a[0, o] = 0.05
                a[:, o - 1] = (0.033, -0.017)
                a[:, o - 2] = (-0.021, 0.015)
                if mixed:
                    a[1, o + 2] = -coeff * 0.05 / np.sqrt(1 - coeff**2)
                if direction == -1:
                    a = np.roll(np.stack((-a[1, ::-1], a[0, ::-1])), 1, axis=1)
                h = np.zeros(n)
                h[o] = field
                z = materialize(
                    (np.full(n, 0.14), np.full(n, 0.135), h, a, np.zeros_like(a))
                )
                one = step(z)
                two = step(one)
                at = o + direction
                idx = int(direction == 1)
                incoming = read(two)[idx, at]
                predicted = 0 if mixed else direction * coeff * 0.05
                cut = two.copy()
                k = 4 + 2 * idx
                cut[at, k : k + 2] = cut[at, k : k + 2].mean()
                three, sham = step(two), step(cut)
                output, control = (read(step(q))[:, o] for q in (three, sham))
                drop = output @ output - control @ control
                delta = np.linalg.norm(output - control)
                err = max(
                    abs(one[at, 22] - H),
                    abs(incoming - predicted),
                    abs(three[o, 22] - sham[o, 22]),
                    abs(
                        output @ output
                        - read(two)[1 - idx, o - direction] ** 2
                        - predicted**2
                    ),
                    abs(drop - predicted**2),
                    abs(delta - abs(predicted)),
                )
                require(err < 1e-13, "first return")
                rows.append(
                    {
                        "direction": direction,
                        "field": field,
                        "mixed": mixed,
                        "H": H,
                        "coefficient": coeff,
                        "incoming": incoming,
                        "drop": drop,
                        "delta": delta,
                        "h3": three[o, 22],
                        "error": err,
                    }
                )
    write("first_return", {"rows": rows})
    print(max(r["error"] for r in rows), rows[:4])


if __name__ == "__main__":
    run()
