"""Score the fixed local only forecast. All exports signed, measured without the turn."""

import hashlib
import json

import numpy as np

from .fabric_freeze import ROOT, pinned
from .strain_panel import FILE, PRIVATE, main, powers, require
from .survivor_graft import OUT, trial, write

PIN = "8dcb54156f0965488793413e40636830746559df7c87166413ab5dfedd12d0df"


def verdict(a, b, x, y, pred):
    actual = a if x > y else b if y > x else None
    return {
        "pred": pred,
        "actual": actual,
        "result": "tie" if actual is None else "hit" if actual == pred else "miss",
        "margin": x - y,
    }


def score(f, rows, name="strain", pin=PIN):
    cases = {row["id"]: row for row in rows}
    sides = {
        k: verdict("L", "R", v["L"], v["R"], f["larger_side"][k])
        for k, v in cases.items()
    }
    matches = []
    for item in f["rows"]:
        a, b = item["ids"]
        require(cases[a]["match"] == cases[b]["match"] == item["match"], "match")
        tests = {
            k: verdict(a, b, cases[a][k], cases[b][k], item["winner"][k])
            for k in ("peak", "net", "L", "R")
        }
        matches.append({"match": item["match"], "ids": [a, b], "tests": tests})
    tests = {k: [m["tests"][k] for m in matches] for k in ("peak", "net", "L", "R")}
    tests["larger_side"] = list(sides.values())
    totals = {
        k: {w: sum(q["result"] == w for q in v) for w in ("hit", "miss", "tie")}
        for k, v in tests.items()
    }
    baseline = {}
    for k in ("peak", "net", "L", "R"):
        picks = []
        for m in matches:
            a, b = m["ids"]
            require(cases[a]["side"] == cases[b]["side"], "same side")
            if name == "strain":
                picks.append(a if cases[a]["source"] == "pair" else b)
            else:
                picks.append(max((a, b), key=lambda i: cases[i]["t"]))
        baseline[k] = {
            "strategy": "paired" if name == "strain" else "later",
            "hits": sum(q["actual"] == p for q, p in zip(tests[k], picks)),
            "agreement": sum(q["pred"] == p for q, p in zip(tests[k], picks)),
        }
    baseline["larger_side"] = {
        d: sum(q["actual"] == d for q in sides.values()) for d in ("L", "R")
    }
    baseline["larger_side"]["outward"] = sum(
        q["actual"] == ("R" if cases[i]["side"] else "L") for i, q in sides.items()
    )
    print(baseline)
    write(
        name + "_score",
        {
            "freeze": pin,
            "baseline": baseline,
            "panel": f["pin"],
            "matches": matches,
            "sides": sides,
            "totals": totals,
            "rows": [{k: v for k, v in r.items() if k != "trace"} for r in rows],
        },
    )
    print(totals)


def run(
    march,
    fn,
    *,
    name="strain",
    pin=PIN,
    filename="freeze.json",
    folder=PRIVATE,
    path=FILE,
):
    f = pinned(ROOT / "work/geodesic_correspondence/strain" / filename, pin)
    require(hashlib.sha256(path.read_bytes()).hexdigest() == f["pin"], "inputs")
    ids = json.loads((folder / "ids.json").read_text())
    rows = []
    with np.load(path, allow_pickle=False) as inputs:
        require(
            sorted(k for m in f["rows"] for k in m["ids"])
            == sorted(f["larger_side"])
            == inputs["id"].tolist(),
            "identities",
        )
        for label, (key, group) in ids.items():
            t, side, src = label.split("_")
            i = inputs["id"].tolist().index(key)
            require(group == inputs["match"][i], "group")
            q = np.load(folder / (key + ".npy"), allow_pickle=False)
            if name == "strain_within":
                require(not q[2:, [0, -1]].any(), "quiet pad")
                q = np.pad(q, ((0, 0), (1024, 1024)), mode="edge")
            budget = powers(q)
            result = trial(march, fn, q, int(side), name + "_" + key)
            with np.load(OUT / f"graft_{name}_{key}.npz", allow_pickle=False) as arc:
                require(
                    np.array_equal(arc["local"][:17], inputs["local"][i]), "history"
                )
            left, right = np.array(result["trace"][-1]["net"])[:, 2].tolist()
            peak_t = max(result["trace"], key=lambda q: q["gain"])["t"]
            rows.append(
                dict(
                    id=key,
                    match=group,
                    t=int(t),
                    side=int(side),
                    source=src,
                    budget=budget.tolist(),
                    L=left,
                    R=right,
                    net=left + right,
                    peak_t=peak_t,
                    **result,
                )
            )
            write(name + "_raw", {"freeze": pin, "rows": rows})
            print(key, result["peak"], left, right, flush=True)
    score(f, rows, name, pin)


if __name__ == "__main__":
    main(run)
