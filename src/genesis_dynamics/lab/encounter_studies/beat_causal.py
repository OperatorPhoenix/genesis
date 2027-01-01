"""Finite predeclared projected beat comparison. Native CSR spot checks only."""

import numpy as np

from .bound_beat import trials
from .dark_force import raw
from .fabric_freeze import pinned
from .gap_probe import inject
from .gap_recoil import materialize, step
from .gap_release import require, rule, start
from .plane import OUT
from .remote_match import refine

PIN = "50546555a0e7ae0ab36e429e26d29e6d769f0aaae3c1dfa4d071a4d5b7535db5"
N = 4608
mid = N // 2
core = slice(mid - 64, mid + 64)
plan = pinned(OUT / "beat_causal_plan.json", PIN)
cuts = np.array(plan["cuts"])
labels = ("even", "odd", "mixed")


def evolve(z, dual, st):
    v = start(N)
    inject(v, z, 1.0)
    q = raw(v)
    err = 0.0
    guard = 1.0
    ports = []
    logs = []
    old = None
    outside = abs(np.arange(N) - mid) > 24
    for t in range(plan["last_tick"] + 1):
        r, s, h, a, b = q
        guard = min(guard, r.min(), s.min(), 1.19 - abs(a).max(), 1.19 - abs(b).max())
        if t == 1:
            require(abs(a - z).max() < 1e-14, "injection")
        if t % 512 < 12:
            if t % 512 == 0:
                native = materialize(q)[mid - 128 : mid + 128]
            else:
                native = st.step(native.ravel()).reshape(-1, 23)
                err = max(err, abs(materialize(q)[core] - native[64:-64]).max())
        if t % 2 == 0:
            ports.append([a[1, mid - cuts], a[0, mid + cuts]])
            if t and t % 8 == 0:
                restored = np.vstack(
                    ((-1) ** (t // 8) * a[:, core], r[core], h[core], old)
                ).ravel()
                logs.append(
                    [
                        *(restored @ dual),
                        np.sum(b[:, outside] ** 2),
                        np.sum(a[:, outside] ** 2),
                        np.sum(b * b),
                        np.sum(a * a),
                        abs(h[outside]).max(),
                    ]
                )
        else:
            old = r[core]
        if t < plan["last_tick"]:
            q = step(q)
    require(guard > 0.01 and err < 1e-12, "active and native")
    return np.array(ports), np.array(logs), np.array([err, guard])


def run():
    require(N // 2 > 112 + plan["last_tick"], "padding")
    vec = [np.pad(z, ((0, 0), ((N - z.shape[1]) // 2,) * 2)) for z in trials()]
    dual, lam = refine(128)
    _, st = rule(256, "base")
    archive = {"lam": lam}

    def save(key, z):
        for field, val in zip(
            ("port", "log", "checks"), evolve(z, dual, st), strict=True
        ):
            archive[key + field] = val
        print(key, flush=True)

    save("blank", 0 * vec[0])
    for i, (f, s) in enumerate(((0, 1), (2, 3), (0, 3))):
        for k, eps in enumerate(plan["eps"]):
            for rel in (1, -1):
                for sign in (1, -1):
                    save(
                        f"{i}_{k}_{rel}_{sign}",
                        sign * eps * (vec[f] + rel * vec[s]) / np.sqrt(2),
                    )
    np.savez_compressed(OUT / "beat_causal.npz", **archive)


if __name__ == "__main__":
    run()
