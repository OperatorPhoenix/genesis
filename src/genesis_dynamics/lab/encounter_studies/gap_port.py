"""Prepared split-clock port currents on the negative-turn native CSR."""

import numpy as np

from .fabric_freeze import ROOT, pinned
from .gap_probe import inject
from .gap_release import require, rule, start, wave, write

N = 256
J = np.arange(N) - N // 2
CUT = np.array([-21, 20]) + N // 2


def trace(st, packet, eps):
    v = start(N)
    inject(v, packet, eps)
    records = []
    guard = 1.0
    for t in range(1, 9):
        v = st.step(v.ravel()).reshape(v.shape)
        guard = min(guard, float(v[:, :22].min()))
        a, b = wave(v[:, :8]), wave(v[:, 8:16])
        probe, src = (a, b) if t % 2 else (b, a)
        if t == 1:
            require(abs(probe - eps * packet).max() < 1e-14, "launch")
        power = (src**2).sum(0)
        ref = np.stack([v[:, 22], (v[:, 0] - v[:, 1]) / 2, (v[:, 8] - v[:, 9]) / 2])
        records.append((probe, ref, float(J @ power / power.sum())))
    require(guard > 0, "rail sign")
    return records


def score(st, base, packet, eps):
    data = trace(st, packet, eps)
    ports = []
    changes = []
    residual = 0.0
    for i, (z, h, c) in enumerate(data):
        delta = h - base[i][1]
        changes.append([i + 1, *abs(delta).max(axis=1).tolist(), c - base[i][2]])
        if i % 2:
            continue
        ports.append(np.stack([z[0, CUT], z[1, CUT + 1]], axis=1))
        current = z[0] ** 2 - np.roll(z[1], -1) ** 2
        after = (data[i + 1][0] ** 2).sum(0)
        residual = max(
            residual,
            float(abs(after - (z**2).sum(0) - np.roll(current, 1) + current).max()),
        )
    require(residual < 1e-16, "continuity")
    return {
        "ports": np.array(ports).tolist(),
        "changes": changes,
        "continuity": residual,
    }


def flux(pair, eps, unit):
    ports = np.array([r["ports"] for r in pair]) / eps
    return (
        (ports[..., 0] ** 2 - ports[..., 1] ** 2).sum(axis=(0, 1)) / (4 * unit)
    ).tolist()


def run():
    digest = "45eb210b4112eb94a9a6ebe329befeb2de042f57f66a2bd61ea7c14fbfc37088"
    spec = pinned(ROOT / "work/geodesic_correspondence/recoilport/native.json", digest)
    require(spec["sites"] == [-40, 40], "ports")
    csr, st = rule(N, "base")
    base = trace(st, np.zeros((2, N)), 0.0)
    rows = []
    for case in spec["cases"]:
        original = case["expected_net"]
        corrected = [-0.0007, -0.0003] if case["id"] == "distinct" else original
        for eps in (0.0005, 0.00025):
            pair = []
            for key in ("real", "imag"):
                z = np.zeros((2, N))
                z[:, abs(J) <= 40] = case[key]
                pair.append(score(st, base, z, eps))
            net = flux(pair, eps, spec["flux"])

            def hit(interval, values=net):
                return all(interval[0] <= v <= interval[1] for v in values)

            print(case["id"], eps, net, hit(original), hit(corrected))
            rows.append(
                {
                    "name": case["id"],
                    "eps": eps,
                    "original": original,
                    "corrected": corrected,
                    "original_hit": hit(original),
                    "corrected_hit": hit(corrected),
                    "net": net,
                    "pair": pair,
                }
            )
    write(
        "gap_port",
        {"csr": csr.csr_sha256, "digest": digest, "unit": spec["flux"], "rows": rows},
    )


if __name__ == "__main__":
    run()
