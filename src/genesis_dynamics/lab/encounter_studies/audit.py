"""Measured one-step guards for the delayed, pure-load return."""

import json
from collections import Counter

import numpy as np

from ..challenge import compare
from ..runtime import digest, require
from ..search import medium
from .screen import CHOSEN, OUT, glyphs, m, run, start


def advance(x, s):
    i, k, *_ = m.META[s]
    seq, dx, _ = m.DATA["cycles"][i]
    return x + dx[k], seq[(k + 1) % len(seq)]


def inspect(z, w, x, s):
    csr, st = medium(CHOSEN, len(z))
    y, q = advance(x, s)
    require(0 <= x < len(z) - 1 and 0 <= y < len(z) - 1, "edge")
    a = abs(z[x : x + 2, :4]).min()
    require(
        a > 0 and int((z[x : x + 2, :4].ravel() < 0) @ (1 << np.arange(8))) == s, "mask"
    )
    targets = y * 7 + np.array([0, 1, 2, 3, 7, 8, 9, 10])
    idx = csr.row_off[targets].astype(int)[:, None] + np.arange(25)
    ids = np.stack([j[idx] for j in (st.j0, st.j1, st.j2)], axis=2)
    core = st.sm_f64[idx] != 0
    off = (ids // 7 < x) | (ids // 7 > x + 1)
    prod = core & ~off.any(2)
    require((prod.sum(1) == 2).all() and (core.sum(1) == 8).all(), "terms")
    u = z.ravel()[ids]
    e = abs(u[off & core[:, :, None]]).max()
    orient = 1 - 2 * ((q >> np.arange(8)) & 1)
    p = u.prod(2)
    signed = orient[:, None] * st.sm_f64[idx] * p
    require((signed[prod] > 0).all(), "alignment")
    good = (signed * prod).sum(1)
    other = signed * (core & ~prod)
    load = st.m_f64[idx] * abs(p)
    den = 16 / 11 + load.sum(1)
    predicted = signed.sum(1) / den
    actual = orient * w.ravel()[targets]
    tau = 2**-20
    require(
        abs(actual - np.sign(predicted) * np.maximum(abs(predicted) - tau, 0)).max()
        < 2e-14,
        "row parity",
    )
    bound = (16 * a**3 - 48 * e) / (16 / 11 + 81) - tau
    measured = ((good - abs(other).sum(1)) / den).min() - tau
    require(bound <= 0 or actual.min() >= bound - 1e-13, "bound")
    return {
        "x": x,
        "mask": s,
        "next_x": y,
        "next_mask": q,
        "a": a,
        "e": e,
        "sign": bound > 0,
        "strong": bound > e,
        "measured": measured > e,
        "signs_kept": actual.min() > 0,
        "above_half": actual.min() > 0.5,
        "quiet": e <= 0.01,
        "rows": np.stack(
            [good, other.sum(1), abs(other).sum(1), (load * ~core).sum(1), den, actual],
            1,
        ).tolist(),
    }


def track(h, t, x, s):
    first = {}
    last = {}
    events = {}
    for i in range(t, len(h) - 1):
        r = inspect(h[i], h[i + 1], x, s)
        for k in ("sign", "strong", "measured", "signs_kept", "above_half", "quiet"):
            if not r[k]:
                last[k] = i
            if not r[k] and k not in first:
                first[k] = i
                events[i] = r
        if not r["signs_kept"]:
            break
        x, s = advance(x, s)
    return {"first": first, "last": last, "events": events}


def fate(h):
    live = h[:, :, :4].any((1, 2))
    return {
        "dead": int(live.sum()) if not live[-1] else None,
        "tail": list(glyphs(h[-1])),
        "trace": digest(h),
    }


def legacy():
    OUT.mkdir(parents=True, exist_ok=True)
    old = json.loads((OUT.parent / "roadmap/E14.json").read_text())["result"]["release"]
    rows = []
    natural = {}
    for r in old:
        if r["support"][1][2] is not None:
            continue
        d, f, b, t = [r[k] for k in ["gap", "stimulus", "phase", "release"]]
        new = compare(CHOSEN, d, f, b, t)
        require(
            new["hash"] == r["hash"]
            and [x["trace"] for x in new["outcomes"]]
            == [x["trace"] for x in r["outcomes"]],
            "legacy",
        )
        z = np.zeros((65, 7))
        z[21:28, :4] = r["release_states"][1]
        h = run(CHOSEN, z, 96)
        require(digest(h) == r["outcomes"][1]["trace"], "raw")
        a = start(f, 65, 24)
        x, s = next(glyphs(run(CHOSEN, a, t)[-1], 0))
        rows.append(dict(key=[d, f, b, t], **fate(h), guard=track(h, 0, x, s)))
        key = f"{d}/{f}/{b}"
        if key not in natural:
            z = start(f, 321, 144) + start("none", 321, 144 + d, (7, 143)[b])
            g = run(CHOSEN, z, 128)
            ref = run(CHOSEN, start("none", 321, 144 + d, (7, 143)[b]), 128)
            require(
                all(
                    list(glyphs(i)) == list(glyphs(j))
                    for i, j in zip(g[-39:], ref[-39:])
                ),
                "partner",
            )
            require(not g[:, [0, -1]].any(), "seam")
            natural[key] = dict(
                **fate(g),
                sites=int(g[-1, :, :4].any(1).sum()),
                guard=track(g, t, x + 120, s),
                begin=t,
                partner=track(g, 0, 144 + d, (7, 143)[b]),
            )
    require(len(rows) == 42, "count")
    print(
        Counter(x["dead"] for x in rows), Counter(x["sites"] for x in natural.values())
    )
    require(all(r["dead"] for r in rows), "survivor")
    return rows, natural


def write(name, data):
    (OUT / (name + ".json")).write_text(json.dumps(data, default=lambda x: x.item()))


if __name__ == "__main__":
    write("legacy", legacy())
