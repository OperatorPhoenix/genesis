"""Diagnostic partner removals with unchanged subsequent law, retaining all outgoing states."""

import ctypes
import subprocess
import tempfile
from pathlib import Path

import numpy as np

from .pair_clocks import kick, mix, require, step, template, write

N = 12800
J = np.arange(N) - N // 2
HORIZON = 8192


def flat(q):
    return np.vstack(q).copy(order="C")


def views(z):
    return z[0], z[1], z[2], z[3:5], z[5:7]


def powers(z):
    return (z[3:5].reshape(2, -1, 2) ** 2).sum((0, 1))


def audit(march):
    q = mix(256, 24, 2)
    z = flat(q)
    for _ in range(64):
        q = step(q)
    march(z, 64)
    require(abs(z - flat(q)).max() < 1e-13, "compiled step")


def replay(march, base, side):
    n = base.shape[1]
    j = np.arange(n) - n // 2
    x = base.copy()
    y = flat(kick(views(x), n // 2 + side, 1e-6))
    delta = np.sqrt(((x - y) ** 2).sum())
    sidewin = abs(j - side) <= 8
    budget = powers(x)
    trace = []
    for t in range(0, HORIZON + 1, 128):
        if t:
            march(x, 128)
            march(y, 128)
        p = (x[3:5] ** 2).sum(0)
        angle = np.arctan2(x[4, n // 2 + side], x[3, n // 2 + side])
        error = ((x - y) ** 2).sum(0)
        trace.append(
            [
                t,
                np.sqrt(error.sum()) / delta,
                np.sqrt(error[sidewin].sum()) / delta,
                p[sidewin].sum(),
                (j[sidewin] - side) @ p[sidewin] / p[sidewin].sum(),
                angle,
                p[(j < -16) | (j > 40)].sum(),
            ]
        )
        require(
            abs(powers(x) - budget).max() < 1e-9 and not x[2, [0, -1]].any(),
            "budget/seam",
        )
    logs = np.array(trace)
    logs[:, 5] = np.unwrap(logs[:, 5]) - logs[0, 5]
    return {"trace": logs.tolist(), "powers": budget.tolist(), "delta": float(delta)}


def run(march, reset=False):
    audit(march)
    base = flat(mix(N, 24, 2))
    quiet = flat(template(N, 0, 0))
    quiet[:] = quiet[:, 0, None].copy()
    quiet[3:] = 0
    rows = []
    last = 0
    for t in (0, 1792, 4096):
        march(base, t - last)
        last = t
        for side in (0, 24):
            for mode in ("cut10", "cut13") if reset else ("full", "cut10", "cut13"):
                x = base.copy()
                if mode != "full":
                    remove = (J > int(mode[3:])) if side == 0 else (J <= int(mode[3:]))
                    x[:, remove] = quiet[:, remove]
                if reset:
                    target = powers(flat(template(N, 2 if side else 0, side)))
                    factors = np.sqrt(target / powers(x))
                    for parity in (0, 1):
                        x[3:5, parity::2] *= factors[parity]
                    require(abs(powers(x) - target).max() < 1e-12, "solo budget")
                row = replay(march, x, side)
                print(t, side, mode, row["trace"][-1], flush=True)
                rows.append(dict(t=t, side=side, mode=mode, **row))
                write("pair_reset" if reset else "pair_removal", {"rows": rows})
    if reset:
        return
    for side in (0, 24):
        row = replay(march, flat(template(N, 2 if side else 0, side)), side)
        print(side, "solo", row["trace"][-1], flush=True)
        rows.append(dict(t=0, side=side, mode="solo", **row))
    write("pair_removal", {"rows": rows})


def main(callback=None):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "paired.dll"
        subprocess.run(
            [
                "gcc",
                "-O3",
                "-ffp-contract=off",
                "-shared",
                "-fPIC",
                str(Path(__file__).with_name("paired_step.c")),
                "-o",
                str(path),
            ],
            check=True,
        )
        dll = ctypes.CDLL(str(path))
        fn = dll.march
        array = np.ctypeslib.ndpointer(dtype=np.float64, ndim=2, flags="C_CONTIGUOUS")
        fn.argtypes = [ctypes.c_int, ctypes.c_int, array, array]

        def march(x, t):
            require(
                x.shape[0] == 7 and fn(x.shape[1], t, x, np.empty_like(x)) == 1,
                "branch",
            )

        try:
            import sys

            if callback is None:
                run(march, "--reset" in sys.argv)
            else:
                callback(march, fn)
        finally:
            import sys

            if sys.platform == "win32":
                import _ctypes

                _ctypes.FreeLibrary(dll._handle)


if __name__ == "__main__":
    main()
