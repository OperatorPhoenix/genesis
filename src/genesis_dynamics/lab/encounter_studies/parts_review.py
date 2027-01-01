"""Fixed survivor medium. Retain original score alongside diagnostic crossings."""

from .graft_review import describe, dual, read, require, write


def run():
    rows = []
    hybrids = read("signal_parts")
    require(len(hybrids) == 8, "hybrids")
    for base in read("graft_review"):
        orig = base["original"]
        score = orig["score"]
        t, side = score["t"], score["side"]
        group = base["observed"]["survivors"]
        panel = {"00": group["011"], "11": group["111"]}
        for q in hybrids:
            if (t, side) == (q["t"], q["side"]):
                panel[q["key"]] = dict(
                    describe(dict(q, t=f"parts_{t}")), audit=q["audit"]
                )
        require(set(panel) == {"00", "01", "10", "11"}, "crosses")
        for k, v in sorted(panel.items()):
            print(
                t, side, k, *[round(v[s], 9) for s in ("peak", "end", "slip", "net128")]
            )
        rows.append(
            dual(
                orig["target"],
                score,
                survivors=panel,
                collective={
                    "peak_interaction": panel["11"]["peak"]
                    + panel["00"]["peak"]
                    - panel["10"]["peak"]
                    - panel["01"]["peak"]
                },
                exports=base["observed"]["exports"],
                returns=base["observed"]["returns"],
                unresolved=base["observed"]["unresolved"]
                + ["direction at tiny amplitudes can be ill-conditioned"],
            )
        )
    write(
        "parts_review",
        {
            "order": "norm,orientation at paired h and radii. 1 paired 0 sham",
            "rows": rows,
        },
    )


if __name__ == "__main__":
    run()
