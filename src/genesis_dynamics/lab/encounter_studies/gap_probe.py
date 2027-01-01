"""Native dark-lineage incidence on new128. Readouts never enter the step."""

import numpy as np

from .gap_mode import expected, fixed, require, rule, source, transport, wave, write


def turn(z, h):
    x, y = z
    return np.stack(((1 - h * h) * x - 2 * h * y, (1 - h * h) * y + 2 * h * x)) / (
        1 + h * h
    )


def pulse(j, phase):
    carrier = np.array([1, 0, -1, 0])[(j + phase) % 4]
    f = carrier * np.cos(np.pi / 2 * np.clip((j + 44) / 28, -1, 1)) ** 2
    f[abs(j + 44) >= 28] = 0
    packet = np.stack([f, 0.5 * f])
    return packet


def inject(v, packet, e):
    x, y = turn(packet * e, v[:, 22])
    change = np.stack([x, -x, y, -y], axis=1) * ((v[:, 8] - v[:, 9]) / 2)[:, None]
    for i in (12, 18):
        v[:, i : i + 4] += change


def run():
    n = 800
    j = np.arange(n) - n // 2
    ticks = 321
    csr, st = rule(n, "base")
    empty = np.zeros((8, n, 4))
    empty[:, :, 0] = fixed(0)[1]
    clock = empty.copy()
    clock[:, n // 2 - 64 : n // 2 + 64] = source()
    refs = [expected(clock, t) for t in range(16)]

    def step(v):
        return st.step(v.ravel()).reshape(v.shape)

    def split(p):
        return (
            np.array([p[j < -12].sum(), p[abs(j) <= 12].sum(), p[j > 12].sum()])
            / p.sum()
        )

    v = refs[0]
    baseline = []
    drift = 0.0
    for t in range(ticks + 1):
        src = wave(v[:, 8:16] if t % 2 else v[:, :8])
        power = (src**2).sum(0)
        baseline.append((src, j @ power / power.sum(), v[:, 22]))
        drift = max(drift, float(abs(v - refs[t % 16]).max()))
        v = step(v)
    print("baseline", drift, flush=True)
    rows = []
    for phase in (0, 1):
        packet = pulse(j, phase)
        free = packet
        tangent = packet
        for t in range(2, ticks, 2):
            free = transport(free)
            tangent = turn(transport(tangent), -baseline[t][2])
        print("linear", phase, split((tangent**2).sum(0)), flush=True)
        for quiet in (True, False):
            for e in (0.0005, -0.0005, 0.00025, -0.00025):
                v = expected(empty, 0) if quiet else refs[0].copy()
                inject(v, packet, e)
                logs = []
                guard = 1.0
                err = peak = 0.0
                for t in range(1, ticks + 1):
                    v = step(v)
                    guard = min(guard, float(v[:, :22].min()))
                    a, b = wave(v[:, :8]), wave(v[:, 8:16])
                    probe, src = (a, b) if t % 2 else (b, a)
                    if t == 1:
                        require(abs(probe - e * packet).max() < 1e-14, "preimage")
                    p = (probe**2).sum(0)
                    err = max(err, float(abs(p.sum() / (e**2 * (packet**2).sum()) - 1)))
                    s = (src**2).sum(0)
                    if quiet:
                        require(not v[:, 22].any() and s.sum() < 1e-24, "quiet")
                        continue
                    original, c, h = baseline[t]
                    delta = float(abs(src - original).max())
                    peak = max(peak, delta)
                    logs.append(
                        [
                            float((j @ s / s.sum() - c) / e**2),
                            delta / e**2,
                            float(abs(v[:, 22] - h).max() / e**2),
                        ]
                    )
                require(guard > 0 and err < 1e-8, "power")
                parts = split(p)
                ref = free if quiet else tangent
                far = []
                for cut in (12, 24, 32, 40, 64):
                    ix = j < -cut
                    far.append(
                        [
                            cut,
                            float(p[ix].sum() / p.sum()),
                            float((ref[:, ix] ** 2).sum() / (packet**2).sum()),
                            float(
                                ((probe[:, ix] / e - free[:, ix]) ** 2).sum()
                                / (packet**2).sum()
                            ),
                        ]
                    )
                require(abs(probe / e - ref).max() < 1e-5, "tangent check")
                residual = None if quiet else float(abs(probe / e - tangent).max())
                print(phase, quiet, e, parts, logs[-1:] or None, residual, flush=True)
                rows.append(
                    {
                        "far": far,
                        "phase": phase,
                        "quiet": quiet,
                        "eps": e,
                        "parts": parts.tolist(),
                        "guard": guard,
                        "error": err,
                        "response": logs,
                        "peak": peak,
                        "linear_error": residual,
                        "linear_parts": split((tangent**2).sum(0)).tolist(),
                    }
                )
    for i in (4, 12):
        block = rows[i : i + 4]
        require(
            all(abs(r["far"][1][1] - r["far"][1][2]) < 1e-10 for r in block), "left"
        )
        require(abs(block[0]["peak"] / block[2]["peak"] - 4) < 0.01, "source scaling")
        require(
            abs(block[0]["response"][-1][0] - block[1]["response"][-1][0]) < 0.001,
            "sign",
        )
    write("gap_probe", {"csr": csr.csr_sha256, "baseline": drift, "rows": rows})


if __name__ == "__main__":
    run()
