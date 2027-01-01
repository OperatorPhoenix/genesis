"""Build an offline census from local evidence without running trajectories."""

import gzip
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

from ..kernel import PIN, PREFIX, ROOT
from .fabric_freeze import pinned
from .joint_ledger import ledger
from .stock_filter import require

LAB = ROOT / "work/geodesic_lab"
MAP = ROOT / "work/relational_physics/map.json"
ARCHIVE_BLOB = "e65281aff25dad159f4d6ea74f1a391a3d8d63a2"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def box(
    section, key, candidate, grain, bridge, status, result, limit, anchor, detail=None
):
    return {
        "section": section,
        "key": key,
        "candidate": candidate,
        "grain": grain,
        "bridge": bridge,
        "status": status,
        "result": result,
        "limit": limit,
        "anchor": anchor,
        "detail": detail,
    }


def archive_rows(data):
    seen = set()
    for line, raw in enumerate(gzip.decompress(data).splitlines(), 1):
        r = json.loads(raw)
        if r.get("schema_version") != "geodesic_ledger_v1":
            yield box(
                "Archive notes",
                str(line),
                r.get("lane"),
                "outside v1",
                "summary",
                "ungraded",
                r.get("experiment"),
                "Excluded from run counts",
                str(line),
                r,
            )
            continue
        key = r["run_id"]
        require(key and key not in seen, "duplicate archived run")
        seen.add(key)
        yield box(
            "Archive runs",
            key,
            r["lane"],
            r["track"] + " · " + r["substrate"],
            r["experiment"],
            r["outcome"],
            r["morphology"],
            r["notes"],
            r["csr_hash"] or "no CSR recorded",
            r,
        )


def fact_rows(facts):
    for i, f in enumerate(facts):
        s = f["scope"]
        require(type(f["value"]) is bool, "expected binary proposition")
        yield box(
            "Engine facts",
            str(i),
            s["rule"],
            s["grade"],
            s["preparation"],
            "supported" if f["value"] else "contradicted",
            f["key"],
            s["observable"] + " · " + s["horizon"],
            f["sha256"],
            f,
        )


def mapped_rows(m):
    obs = m["obligations"]
    links = defaultdict(list)
    for r in obs["obligations"]:
        for key in r["evidence"]:
            links[key].append(r["id"])
        yield box(
            "Obligations",
            r["id"],
            r["title"],
            "joint requirement",
            ", ".join(r["requires"]),
            r["status"],
            r["test"],
            "Links indicate relevance only",
            str(len(r["evidence"])) + " linked claims",
            r,
        )
    for c in m["claims"]:
        yield box(
            "Mapped claims",
            c["id"],
            c["title"],
            c["grade"],
            ", ".join(links[c["id"]]),
            c["grade"],
            c["result"],
            c["limit"],
            ", ".join(c["sources"]),
            c,
        )
    for i, (name, prep, rule, key) in enumerate(obs["scope_exclusions"]):
        yield box(
            "Exclusions",
            str(i),
            name,
            "scoped",
            prep,
            "excluded",
            rule,
            "Within listed assumptions",
            key,
        )
    for q in m["questions"]:
        yield box(
            "Research questions",
            q["id"],
            q["title"],
            "prospective",
            ", ".join(q["needs"]),
            "test",
            q["test"],
            q["warning"],
            ", ".join(q["links"]),
            q,
        )
    for p in obs["precursors"]:
        yield box(
            "Precursors",
            p["name"],
            p["name"],
            "source",
            p["hypotheses"],
            "indexed",
            "Earlier result",
            "Check hypotheses",
            p["path"],
            p,
        )
    for i, r in enumerate(m["lean"]):
        yield box(
            "Lean index",
            str(i),
            r["module"],
            r["kind"],
            r["name"],
            "indexed",
            r["statement"],
            "Source index only, no new build",
            str(r["line"]),
            r,
        )


def survey(rows):
    runs = [r["detail"] for r in rows if r["section"] == "Archive runs"]
    groups = defaultdict(list)
    for r in runs:
        groups[r["lane"], r["track"]].append(r)
    out = []
    for (lane, track), batch in sorted(groups.items()):
        outcomes = Counter(r["outcome"] for r in batch)
        morph = Counter(r["morphology"] for r in batch)
        hashes = {r["csr_hash"] for r in batch if r["csr_hash"]}
        out.append(
            box(
                "Campaign by track",
                lane + "/" + track,
                lane,
                track,
                f"{len(batch)} runs · {len(hashes)} recorded wiring hashes",
                track,
                ", ".join(f"{key} {n}" for key, n in outcomes.items()),
                ", ".join(f"{key} {n}" for key, n in morph.most_common()),
                "Original outcome labels",
                {"outcomes": outcomes, "morphology": morph},
            )
        )
    by_hash = defaultdict(list)
    for r in runs:
        if r["csr_hash"]:
            by_hash[r["csr_hash"]].append(r)
    for key, batch in sorted(by_hash.items()):
        outcomes = Counter(r["outcome"] for r in batch)
        morph = Counter(r["morphology"] for r in batch)
        ids = [r["run_id"] for r in batch]
        out.append(
            box(
                "Archived wiring",
                key,
                ", ".join(sorted({r["lane"] for r in batch})),
                ", ".join(sorted({r["track"] for r in batch})),
                f"{len(batch)} archived runs",
                "mixed outcomes" if len(outcomes) > 1 else next(iter(outcomes)),
                ", ".join(f"{k} {v}" for k, v in outcomes.items()),
                ", ".join(f"{k} {v}" for k, v in morph.items()),
                key,
                ids,
            )
        )
    # Keep exact identity, including the assumptions track and configuration.
    tracks = sorted({r["track"] for r in runs})
    for track in tracks:
        candidates = defaultdict(list)
        for r in runs:
            if r["track"] == track and r["csr_hash"] and r["config_hash"]:
                candidates[r["config_hash"], r["csr_hash"]].append(r)
        for (config, wire), batch in sorted(candidates.items()):
            lanes = {r["lane"] for r in batch}
            if len(lanes) < 2:
                continue
            counts = {
                lane: Counter(r["outcome"] for r in batch if r["lane"] == lane)
                for lane in sorted(lanes)
            }
            hits = [lane for lane, v in counts.items() if v["positive"]]
            regimes = Counter(
                r["summary_metrics"]["regime"]
                for r in batch
                if r["summary_metrics"].get("regime")
            )
            ranges = {}
            for lane in counts:
                for field in ("late_v", "dR_sep"):
                    values = [
                        r["summary_metrics"][field]
                        for r in batch
                        if r["lane"] == lane
                        and type(r["summary_metrics"].get(field)) in (int, float)
                    ]
                    if values:
                        ranges[lane + "/" + field] = [min(values), max(values)]
            out.append(
                box(
                    "Cross-lane matches",
                    track + "/" + config + "/" + wire,
                    ", ".join(counts),
                    track,
                    f"{len(batch)} runs sharing both configuration and wiring",
                    "multiple positive lanes" if len(hits) > 1 else "partial",
                    " · ".join(
                        f"{k} {v['positive']}/{sum(v.values())} positive"
                        for k, v in counts.items()
                    ),
                    ", ".join(f"{k} {v}" for k, v in regimes.items())
                    or "Different launches, controls and horizons possible",
                    wire,
                    {
                        "counts": counts,
                        "regimes": regimes,
                        "observed_ranges": ranges,
                        "runs": [r["run_id"] for r in batch],
                        "assumptions": sorted(
                            {str(r["relaxed_assumptions"]) for r in batch}
                        ),
                    },
                )
            )
    return out


def census():
    hashes = {}

    def load(path):
        raw = path.read_bytes()
        hashes[str(path.relative_to(ROOT))] = digest(raw)
        return json.loads(raw)

    campaign = LAB / PREFIX / "ledger/experiments.jsonl.gz"
    archive = campaign.read_bytes()
    require(
        hashlib.sha1(f"blob {len(archive)}\0".encode() + archive).hexdigest()
        == ARCHIVE_BLOB,
        "archive drift",
    )
    hashes[str(campaign.relative_to(ROOT))] = digest(archive)
    m = load(MAP)
    require(m["meta"]["campaign"] == PIN, "map archive mismatch")
    saved = load(LAB / "natural/constraints.json")
    inv = saved["inventory"]
    require(not inv["missing_files"], "incomplete engine inventory")
    current = ledger()
    require(current == inv["joint_ledger"], "regenerate constraints before census")
    rows = []
    for key, r in current["rows"].items():
        price = (
            "unpriced" if r["rank"] is None else f"rank {r['rank']} · free {r['free']}"
        )
        rows.append(
            box(
                "Joint ledger",
                key,
                r["candidate"],
                r["grain"],
                r["bridge"],
                r["status"],
                r["claim"],
                price,
                ", ".join(r["anchors"]),
                r,
            )
        )
    calibration = pinned(
        ROOT / "work/geodesic_correspondence/jointledger/audit.json",
        "31d250c7e60fea94e956cc04efdb0a14d95e8a62c6a403440c048ae48d43e601",
    )
    require(
        digest((LAB / "natural/joint_ledger.json").read_bytes())
        == calibration["engine"],
        "joint snapshot pin",
    )
    for key, r in calibration["rows"].items():
        require(r["rank"] + r["free"] == len(r["unknowns"]), "calibration rank")
        if key in current["rows"]:
            require(current["rows"][key]["rank"] == r["rank"], "independent rank")
        rows.append(
            box(
                "Rank controls",
                key,
                "Nominal clock" if key != "odd" else "Reflection-odd reading",
                ", ".join(r["unknowns"]),
                ", ".join(r["given"]),
                "conditional",
                r["witness"],
                f"rank {r['rank']} · free {r['free']}",
                "jointledger/audit.json",
                r,
            )
        )
    rows.extend(mapped_rows(m))
    rows.extend(fact_rows(inv["facts"]))
    for key, r in saved["review"]["checks"].items():
        rows.append(
            box(
                "Scope checks",
                key,
                key,
                "engine query",
                "scope test",
                r["status"],
                ", ".join(r["matched"] + r["conflicts"] + r["missing"]),
                "Missing may be a deliberate negative control",
                "constraints.json",
                r,
            )
        )
    for r in load(LAB / "roadmap/ledger.json"):
        require(
            digest((LAB / "roadmap" / r["receipt"]).read_bytes()) == r["sha256"],
            "roadmap receipt mismatch",
        )
        rows.append(
            box(
                "Roadmap",
                r["id"],
                r["mechanism"],
                r["scope"],
                r["action"],
                r["status"],
                r["evidence"],
                r["gap"],
                r["sha256"],
                r,
            )
        )
    rows.extend(archive_rows(archive))
    rows[0:0] = survey(rows)
    known = defaultdict(list)
    for r in rows:
        if r["section"] == "Engine facts":
            known[r["anchor"]].append(r["key"])
    mapped = {x["sha256"] for x in m["sources"].values()}
    for file in sorted((ROOT / "work/geodesic_correspondence").glob("*/audit.json")):
        h = digest(file.read_bytes())
        state = ("map" if h in mapped else "") + (" engine" if h in known else "")
        rows.append(
            box(
                "Audit index",
                file.parent.name,
                file.parent.name,
                "receipt hash",
                "exact file match",
                state.strip() or "no direct match",
                f"{len(known[h])} direct fact anchors",
                "A dependency may also be cited indirectly",
                h,
                known[h],
            )
        )
    require(
        len({(r["section"], r["key"]) for r in rows}) == len(rows),
        "duplicate record keys",
    )
    return {
        "rows": rows,
        "inputs": hashes,
        "archive": PIN,
        "ledger": current,
        "snapshot": m["meta"],
        "calibration": calibration,
        "sections": Counter(r["section"] for r in rows),
        "sources": m["sources"],
        "verdict": m["obligations"]["verdict"],
        "common_witness": m["obligations"]["common_witness"],
    }


def save(data, folder):
    folder.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    (folder / "census.json").write_text(raw, encoding="utf8")
    template = Path(__file__).with_name("census.html").read_text(encoding="utf8")
    (folder / "index.html").write_text(
        template.replace("__DATA__", raw.replace("<", "\\u003c")), encoding="utf8"
    )


if __name__ == "__main__":
    result = census()
    save(result, LAB / "census")
    print(json.dumps(result["sections"]))
