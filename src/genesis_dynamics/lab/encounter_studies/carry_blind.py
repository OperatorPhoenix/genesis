"""Frozen Carry12 scoring. Integer scaled free walk, continuous registers and cut flux."""

import numpy as np

from .fabric_freeze import pinned
from .plane import ROOT
from .rail import OUT, F, R, U, build, pack, require, write


def regions(d, lo, hi):
    return np.array(
        [
            part.sum(axis=1)
            for part in (d[:, : lo - 1], d[:, lo - 1 : hi + 2], d[:, hi + 2 :])
        ]
    )


def exact(z, scale):
    left, right = np.roll(z, 1, axis=1), np.roll(z, -1, axis=1)
    grad = 3 * (right - left)
    vel = np.stack((-grad[0] - 8 * right[1], grad[1] + 8 * left[0]))
    norm = (z * z).sum(axis=0)
    num = np.stack(
        (
            200 * norm,
            (vel * vel + grad * grad).sum(axis=0) + 64 * norm,
            -2 * (grad * vel).sum(axis=0),
        )
    )
    return num * F(1, 200 * scale**2)


def read(q):
    a = q.reshape(-1, 12)
    return ((a[:, 4::4] - a[:, 5::4]) / 2).T


def native(a, b):
    grad = 0.3 * (np.roll(a, -1, axis=1) - np.roll(a, 1, axis=1))
    vel = b - 0.3 * (np.roll(a, 1, axis=1) + np.roll(a, -1, axis=1))
    pair = np.stack(((vel**2 + grad**2 + 0.64 * a**2) / 2, -vel * grad))
    density = np.vstack(((a * a).sum(axis=0), pair.sum(axis=1)))
    flux = np.vstack(
        (
            a[0] ** 2 - np.roll(a[1] ** 2, -1),
            pair[:, 0] - np.roll(pair[:, 1], -1, axis=1),
        )
    )
    return density, flux


def launch(st, row, sign):
    lo, hi = row["sites"]
    horizon = row["horizon"]
    require(lo > horizon + 2 and hi + horizon + 2 < 128, "halo")
    z = np.full((2, 128), 0, object)
    z[:, lo], z[:, hi] = row["xy_numerators"]
    z[:, hi] *= sign
    scale = 1000
    q = np.array(pack([U] * 128, [R] * 128, *(z * F(1, scale))), float)
    currents = np.zeros((3, 3))
    errors = np.zeros(3)
    power = []
    observations = []
    for t in range(horizon + 1):
        a = read(q)
        q = st.step(q)
        require(q.min() > 0, "positive")
        d, j = native(a, read(q))
        target = exact(z, scale)
        errors[0] = max(errors[0], abs(d - target.astype(float)).max())
        if not t:
            initial = target
            currents = regions(d, lo, hi)
        power.append((z * z).sum(axis=0))
        observations.append(d[0])
        errors[1] = max(
            errors[1], abs(currents - regions(target, lo, hi).astype(float)).max()
        )
        errors[2] = max(errors[2], abs(j[:, -1]).max())
        if t < horizon:
            left, right = j[:, lo - 2], j[:, hi + 1]
            currents += np.stack((-left, left - right, right))
            x, y = np.roll(z[0], 1), np.roll(z[1], -1)
            z = np.stack((3 * x - 4 * y, 4 * x + 3 * y))
            scale *= 5
    return (
        initial,
        regions(target, lo, hi),
        np.array(power),
        np.array(observations),
        errors,
        currents,
    )


def run():
    inputs = pinned(
        OUT / "carry_reserved_inputs.json",
        "e661f691d6ab8ebf772cf8e1bb91f56b034e714b468b62b8fe264f6d0e4e51cf",
    )
    forecast = pinned(
        ROOT / "work/geodesic_correspondence/coherence/audit.json",
        "c95d116b9d0e30af2d55a647bdb3dc6ce85e5e781508ff6a1a45509f373861e2",
    )
    csr, st = build(128)
    rows = []
    for row, want in zip(inputs["cases"], forecast["rows"], strict=True):
        require(row["id"] == want["id"] and row["horizon"] == want["horizon"], "pair")
        a, b = [launch(st, row, sign) for sign in (1, -1)]
        delta = a[1] - b[1]
        first = int(np.flatnonzero((a[2] != b[2]).any(axis=1))[0])
        visible = int(np.flatnonzero(abs(a[3] - b[3]).max(axis=1) > 1e-14)[0])
        errors = np.maximum(a[4], b[4])
        tests = {
            "initial": bool(
                (a[0] == b[0]).all()
                and list(a[0].sum(axis=1)) == list(map(F, want["initial"]))
            ),
            "time": first == visible == want["first_power_difference"],
            "precision": bool(max(errors) < 1e-13),
            "right": bool(all(delta[2, 1:])),
        }
        for key, obs in zip(("plus", "minus", "difference"), (a[1], b[1], delta)):
            predicted = np.array(
                [
                    list(map(F, want[key][region]))
                    for region in ("left", "inside", "right")
                ]
            )
            tests[key] = bool((obs == predicted).all())
        print(
            row["id"], first, visible, delta[2].astype(float), errors, tests, flush=True
        )
        rows.append(
            {
                "id": row["id"],
                "first": first,
                "visible": visible,
                "tests": tests,
                "errors": errors.tolist(),
                "right": list(map(str, delta[2])),
                "flux": (a[5] - b[5]).tolist(),
            }
        )
    write("carry_blind", {"rows": rows, "csr": csr.csr_sha256})
    require(all(all(q["tests"].values()) for q in rows), "frozen prediction")


if __name__ == "__main__":
    run()
