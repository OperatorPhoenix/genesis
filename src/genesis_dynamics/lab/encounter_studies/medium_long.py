"""Native size ladder and linear-window test on the minus return."""

import numpy as np

from .medium_seven import OUT, encode, probe, step, write


def run(holdout=False):
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    cases = (
        [(m, n) for m in (-1, 1) for n in (36, 38, 40, 42, 128, 256)]
        if holdout
        else [(-1, n) for n in (16, 20, 24, 32, 48, 64, 96)]
    )
    for m, n in cases:
        st, s = probe(n, m)
        for kind, eps in [("uniform", 1e-7)] + (
            [
                ("uniform", 1e-5),
                ("uniform", 1e-9),
                ("stripe", 1e-7),
                ("stripe_matched", 1e-7),
            ]
            if n in (16, 64)
            else []
        ):
            v = s.copy()
            if kind == "stripe":
                v[3] *= np.tile([1, 1, -1, -1], n // 4)
            v[3] += eps * np.cos(2 * np.pi * np.arange(n) / n)
            if kind == "stripe_matched":
                v[3] *= np.tile([1, 1, -1, -1], n // 4)
            z = encode(v)
            trace = []
            fail = None
            for t in range(1, 1025 if holdout else 2049):
                z = step(st, z)
                if z[:, :20].min() <= 0:
                    fail = t
                    break
                if t % 8 == 0:
                    h = z[:, 20]
                    spec = abs(np.fft.rfft(h - h.mean())) / n
                    trace.append(
                        [t, float(spec[1]), float(np.ptp(h)), int(spec.argmax())]
                    )
            data = np.array(trace)
            rate = None
            if len(trace) >= 128:
                rms = np.sqrt((data[:128, 1].reshape(8, 16) ** 2).mean(1))
                if min(rms) > 1e-14:
                    rate = float(np.polyfit(np.arange(8) * 128, np.log(rms), 1)[0])
            print(n, kind, eps, rate, fail, trace[-1], flush=True)
            rows.append(
                {
                    **({"m": m} if holdout else {}),
                    "n": n,
                    "kind": kind,
                    "eps": eps,
                    "rate": rate,
                    "fail": fail,
                    "trace": trace,
                }
            )
    write("medium_holdout" if holdout else "medium_long", rows)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--holdout", action="store_true")
    run(parser.parse_args().holdout)
