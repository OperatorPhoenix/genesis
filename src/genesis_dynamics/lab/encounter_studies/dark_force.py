"""First occupied response vs later forcing from a distinct timing lineage."""

import numpy as np

from .gap_recoil import c, step, tau
from .gap_release import require, rule, start, wave, write
from .remote_match import refine


def raw(v):
    return (
        (v[:, 0] - v[:, 1]) / 2,
        (v[:, 8] - v[:, 9]) / 2,
        v[:, 22],
        wave(v[:, :8]),
        wave(v[:, 8:16]),
    )


def occupied(q, t):
    r, s, h, a, b = q
    return np.vstack((r, s, h, b if t % 2 else a))


def restored(q, old, t):
    r, _s, h, a, _b = q
    return np.vstack(((-1) ** (t // 8) * a, r, h, old)).ravel()


def run():
    n = 256
    L, beta = refine(n)
    _, st = rule(n, "base")
    initial = start(n)

    def advance(v):
        v = st.step(v.ravel()).reshape(v.shape)
        require(v[:, :22].min() > 0, "active")
        return v

    ref = [raw(initial)]
    v = initial
    for _ in range(96):
        v = advance(v)
        ref.append(raw(v))
    sites = n // 2 + np.array([-19, 19])
    r = ref[7][0][sites]
    near = ref[7][2][sites - 1] + ref[7][2][sites + 1]
    factor = 16 * r * r * 0.6**4 / (c + near + 32 * (1.2 * r - tau) ** 2)
    dual = factor[:, None] * L.reshape(5, n, 2)[3, sites]
    require(dual[:, 0].prod() > 0 and dual[:, 1].prod() < 0, "signs")
    balance = np.sqrt(-dual[0, 1] / dual[1, 1])
    rows = []
    for name, weights in {
        "left": (1, 0),
        "right": (0, 1),
        "both": (1, 1),
        "reverse": (1, -1),
        "balanced": (1, balance),
    }.items():
        z = np.zeros((2, n))
        z[0, n // 2 - 22], z[1, n // 2 + 22] = weights
        first = (np.array(weights) ** 2) @ dual
        # Propagate the second-order coefficient separately. Dark signal
        # scales as sqrt(i eta), its square drives the active h branch.
        eta = 1e-24
        q = (*ref[0][:4], z * np.sqrt(1j * eta))
        forced = {}
        for t in range(1, 97):
            old = q[0]
            q = step(q)
            if t % 8 == 0:
                forced[t] = restored(q, old, t).imag @ L / eta
        require(abs(forced[8] - first).max() < 1e-18, "leading term")
        for eps in (1e-4, 5e-5, np.sqrt(5e-7)):
            v = initial.copy()
            for k in (12, 18):
                v[:, k : k + 4] += (
                    eps
                    * ref[0][1][:, None]
                    * np.stack([z[0], -z[0], z[1], -z[1]], axis=1)
                )
            q = raw(v)
            require(abs(q[4] - eps * z).max() < 1e-14, "injection")
            early = 0.0
            trace = []
            tip = {}
            focus = sites + np.array([1, -1])
            for t in range(1, 97 if eps <= 1e-4 else 12):
                old = q[0]
                v = advance(v)
                q = raw(v)
                if t <= 8:
                    diff = occupied(q, t) - occupied(ref[t], t)
                    if t == 8:
                        observed = diff[2, sites].copy()
                        diff[2, sites] -= eps**2 * factor * np.square(weights)
                    early = max(early, abs(diff).max())
                if t == 9:
                    tip["field"] = (q[2] - ref[t][2])[focus].tolist()
                if t == 10:
                    a, b = ref[t][3][:, focus], q[3][:, focus]
                    tip["power"] = ((b - a) * (b + a)).sum(0).tolist()
                    tip["turn"] = np.arctan2(
                        a[0] * b[1] - a[1] * b[0], (a * b).sum(0)
                    ).tolist()
                    tip["predicted"] = (
                        (b[0] ** 2 - a[0] ** 2)[0].item(),
                        (b[1] ** 2 - a[1] ** 2)[1].item(),
                    )
                    tip["xy"] = (a[0] * a[1]).tolist()
                if t == 11:
                    a, b = ref[t][4][:, focus + [1, -1]], q[4][:, focus + [1, -1]]
                    tip["split"] = ((b - a) * (b + a)).sum(0).tolist()
                if t % 8 == 0:
                    delta = restored(q, old, t) - restored(ref[t], ref[t - 1][0], t)
                    trace.append(
                        {
                            "t": t,
                            "native": (delta @ L).tolist(),
                            "leading": (eps**2 * forced[t]).tolist(),
                            "first_only": (
                                eps**2 * first * beta ** (t // 8 - 1)
                            ).tolist(),
                        }
                    )
            require(early < 1e-13, "first response")
            if eps > 1e-4:
                for k, weight in enumerate(weights):
                    if weight:
                        require(
                            tip["field"][k] > 0
                            and tip["turn"][k] < 0
                            and abs(tip["power"][k]) < 1e-18
                            and tip["split"][k] * (1 - 2 * k) > 0
                            and abs(tip["split"][k] - tip["predicted"][k]) < 1e-18,
                            "early split",
                        )
            else:
                last = trace[-1]
                require(
                    np.linalg.norm(np.subtract(last["native"], last["leading"]))
                    < 0.002 * np.linalg.norm(last["leading"]),
                    "forced endpoint",
                )
            rows.append(
                {
                    "tip": tip,
                    "name": name,
                    "eps": eps,
                    "early": early,
                    "h8": observed.tolist(),
                    "trace": trace,
                }
            )
            print(
                name,
                eps,
                early,
                observed,
                trace[0]["native"],
                trace[-1]["native"],
                trace[-1]["leading"],
                flush=True,
            )
    write(
        "dark_force",
        {
            "rows": rows,
            "proposed_a6": (factor * 0.36).tolist(),
            "dual": dual.tolist(),
            "balance": balance,
            "factor": factor.tolist(),
            "beta": beta.tolist(),
        },
    )


if __name__ == "__main__":
    run()
