"""Pinned symmetric gap with two local carrier references. Forward arithmetic only."""

import hashlib
import json

from mpmath import mp

from .fabric_freeze import ROOT
from .sign_gate import OUT, require


def run():
    pin = hashlib.sha256(
        (ROOT / "work/geodesic_correspondence/clocklight/plan.txt").read_bytes()
    ).hexdigest()
    require(
        pin == "22491d6de0de1e7e1ef02decfb28c91daade23c319a2914354664d8ee04fed7d",
        "plan",
    )
    with mp.workdps(75):
        rows = []
        for beta in (mp.mpf(".2"), mp.mpf(".5")):
            for T in (mp.mpf(1) / 16, mp.mpf(1) / 10, mp.mpf(16) / 9):
                theta = mp.atan(mp.sqrt(T))
                u = mp.cos(theta)
                v = u * beta
                G = mp.sqrt(1 - beta**2)
                for w in (mp.mpf(".01"), mp.mpf(".001")):

                    def slope(x, v=v):
                        return mp.sqrt(1 - (v / mp.cos(x)) ** 2)

                    gap = mp.quad(slope, [theta - w / 2, theta + w / 2])
                    L = gap / w

                    def solve(s, u=u, v=v, gap=gap):
                        # First crossing in a monotone neighborhood. No fit to expansion.
                        lo, hi = mp.mpf(0), mp.mpf(".05")

                        def f(d):
                            return d - s * v * mp.asin(mp.sin(d) / u) - gap

                        require(
                            1 - v / mp.sqrt(u * u - mp.sin(hi) ** 2) > 0, "monotone"
                        )
                        if f(hi) < 0:
                            return None
                        for _ in range(225):
                            mid = (lo + hi) / 2
                            if f(mid) > 0:
                                hi = mid
                            else:
                                lo = mid
                        return (lo + hi) / 2

                    plus, minus = solve(1), solve(-1)
                    row = {
                        "beta": beta,
                        "T": T,
                        "width": w,
                        "u": u,
                        "v": v,
                        "L": L,
                        "gap": gap,
                        "plus": plus,
                        "minus": minus,
                    }
                    if plus is not None and minus is not None:
                        dp = mp.asin(mp.sin(plus) / u)
                        dm = mp.asin(mp.sin(minus) / u)
                        raw = L / G - 1
                        directed = (plus - minus) / (plus + minus) - beta
                        joint = mp.sqrt(plus * minus) / w - 1
                        prediction = (
                            beta**2 * ((9 + 6 * beta**2) * T - G**2) / (24 * G**4)
                        )
                        direction_limit = beta * T * (1 + 3 * beta**2) / (6 * G**2)
                        row.update(
                            {
                                "dq_plus": dp,
                                "dq_minus": -dm,
                                "residual": max(
                                    abs(plus - v * dp - gap), abs(minus + v * dm - gap)
                                ),
                                "raw": raw,
                                "directed": directed,
                                "joint": joint,
                                "joint_limit": prediction,
                                "joint_scaled": joint / w**2,
                                "joint_error": joint - w**2 * prediction,
                                "directed_limit": direction_limit,
                                "directed_error": directed - w**2 * direction_limit,
                                "slow_beat_ticks": 2 * mp.pi / minus,
                                "inverse_min_linear_shift": 1
                                / min(
                                    abs(plus - gap / (1 - beta)),
                                    abs(minus - gap / (1 + beta)),
                                ),
                            }
                        )
                        print(
                            *(
                                float(z)
                                for z in (
                                    beta,
                                    T,
                                    w,
                                    plus,
                                    minus,
                                    raw,
                                    directed,
                                    joint,
                                    joint - w * w * prediction,
                                )
                            )
                        )
                    rows.append(
                        {
                            k: mp.nstr(z, 35) if z is not None else None
                            for k, z in row.items()
                        }
                    )
        (OUT / "clock_light.json").write_text(
            json.dumps({"plan": pin, "rows": rows}, indent=2)
        )


if __name__ == "__main__":
    run()
