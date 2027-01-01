"""Unfiltered entry, passive receiver, ensemble prefixes and perturbation horizons."""

import numpy as np

from .capacity import CENTER, OUT, compile_rows, require, rotation, write


def geometry(z):
    u, v = z[:8:2], z[8::4]
    w = complex(u[0] - u[1], u[2] - u[3])
    y = complex(v[0] - v[1], v[2] - v[3])
    ok = all(
        abs(c) >= l
        and min(a) >= abs(c) / r
        and max(a[0] + a[1], a[2] + a[3]) <= 2 * abs(c)
        for a, c, l, r in ((u, w, 0.1, 10), (v, y, 0.01, 5))
    )
    return ok, w, y


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = rotation()
    csr, st = compile_rows(rows)
    # External extension by one signed unary comparator. No back edge.
    readcsr, reader = compile_rows(rows + [[(1, 8, (4,)), (-1, 8, (6,))]])
    center = np.array(CENTER, float)
    rng = np.random.default_rng(91842)
    launches = {}
    for name in ("box", "positive", "signed"):
        counts = [0] * 65
        zero = 0
        n = 2048
        for _ in range(n):
            z = rng.uniform(-1, 1, 24)
            if name == "box":
                z = center + z * 1e-4
            if name == "positive":
                z = abs(z)
            for t in range(1, 65):
                z = st.step(z)
                if geometry(z)[0]:
                    counts[t] += 1
                    break
                if not z.any():
                    zero += 1
                    break
        launches[name] = {"n": n, "entry": counts, "zero": zero}
        print(name, counts[1], sum(counts), zero, flush=True)
    require(launches["box"]["entry"][1] == 2048, "box")
    prefixes = np.zeros((3, 256), int)
    for _ in range(512):
        z = st.step(center + rng.uniform(-1e-4, 1e-4, 24))
        bits = []
        for _ in range(32):
            bits.append(int(z[4] > z[6]))
            z = st.step(st.step(z))
        for j, start in enumerate((0, 8, 24)):
            prefixes[j, int("".join(map(str, bits[start : start + 8])), 2)] += 1
    stats = []
    for hist in prefixes:
        p = hist[hist > 0] / hist.sum()
        stats.append([len(p), float(-(p * np.log2(p)).sum())])
    print("prefixes", stats, flush=True)
    read = []
    for name in ("center", "box"):
        z = center if name == "center" else center + rng.uniform(-1e-4, 1e-4, 24)
        v = np.r_[z, 0.0]
        lost = []
        errors = []
        closest = 1.0
        for t in range(4097):
            ok, w, y = geometry(z)
            if t:
                require(ok, "sector")
            v = reader.step(v)
            z = st.step(z)
            require(np.array_equal(v[:-1], z), "read back-action")
            if t:
                _, W, Y = geometry(z)
                errors.append(
                    max(
                        abs(W / abs(W) - y / abs(y)),
                        abs(Y / abs(Y) - (w / abs(w)) ** 2),
                    )
                )
                if t % 2:
                    closest = min(closest, abs(w.imag))
                    if v[-1] == 0:
                        lost.append(t)
                    else:
                        require(np.sign(v[-1]) == np.sign(w.imag), "comparator")
        read.append(
            {
                "name": name,
                "erased": len(lost),
                "first": lost[:10],
                "minimum": closest,
                "phase_error": max(errors),
            }
        )
    require(max(r["phase_error"] for r in read) < 1e-12, "phase")
    # A nonzero bit inside the readout deadzone is a genuine missed sign.
    from fractions import Fraction

    from ..kernel import law

    planted = []
    for sign in (-1, 1):
        exact = CENTER.copy()
        for j in range(16, 20):
            exact[j] += Fraction(sign, 10**8)
        launch = law.step_exact_fraction(csr, exact)
        out = law.step_exact_fraction(readcsr, launch + [0])[-1]
        require(
            (launch[4] - launch[6]) * sign > 0 and out == 0, "exact comparator miss"
        )
        planted.append([str(launch[4] - launch[6]), str(out)])
    probe = center.copy()
    probe[4] += 1e-8
    require(
        probe[4] > probe[6] and reader.step(np.r_[probe, 0.0])[-1] == 0, "planted miss"
    )
    sensitivity = []
    for sustained in (False, True):
        for eps in (1e-12, 1e-8, 1e-4, 1e-2):
            gen = np.random.default_rng(330)
            samples = []
            for _ in range(32):
                z = center + gen.uniform(-1e-4, 1e-4, 24)
                v = z.copy()
                first = None
                exit_tick = None
                wrong = 0
                angles = []
                for t in range(1, 161):
                    z = st.step(z)
                    if t == 1 or sustained:
                        v += gen.uniform(-eps, eps, 24)
                    v = st.step(v)
                    ok, w, _ = geometry(v)
                    if not ok and exit_tick is None:
                        exit_tick = t
                    if t % 2:
                        if (v[4] > v[6]) != (z[4] > z[6]):
                            if first is None:
                                first = t
                            wrong += 1
                        if t in (1, 21, 81, 159):
                            angles.append(float(abs(w)))
                samples.append([first, exit_tick, wrong, angles])
            sensitivity.append(
                {"continuous": sustained, "eps": eps, "samples": samples}
            )
            print(
                sustained,
                eps,
                np.median([r[0] or 161 for r in samples]),
                sum(r[1] is not None for r in samples),
                flush=True,
            )
    print(read, flush=True)
    write(
        "angle",
        {
            "csr": csr.csr_sha256,
            "reader": readcsr.csr_sha256,
            "launches": launches,
            "read": read,
            "planted": planted,
            "prefixes": prefixes.tolist(),
            "stats": stats,
            "sensitivity": sensitivity,
        },
    )


if __name__ == "__main__":
    run()
