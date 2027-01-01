"""Research protocols. Rebuild or query a capability without coupling the physics to observations."""

import argparse
import hashlib
import importlib
import json
import platform
import sys
import time

import numpy as np

from .kernel import HERE, PIN, ROOT
from .receipt import atomic
from .runtime import require

STORE = ROOT / "work/geodesic_lab/roadmap"
# Owner, applicable scope, planned next action. Evidence is written only after successful execution.
PLAN = [
    (
        "Response",
        "GENESIS tangent / THEIA steering",
        "direct cubic roller",
        "measure directional pulse response",
    ),
    (
        "Retention",
        "Theory four-cycle",
        "positive active patch, 21 channels",
        "polarization.verify",
    ),
    (
        "Stability",
        "ARCHĒ enclosures / THEIA topology_solver",
        "bounded branch",
        "certify and reject transfers",
    ),
    (
        "Causality",
        "THEIA leverage / resultant",
        "recorded inputs",
        "match intervention to local prediction",
    ),
    (
        "Topology",
        "THEIA topology / GENESIS observables",
        "declared thresholds",
        "track merges, debris and seams",
    ),
    (
        "Quotients",
        "ARCHĒ lumpability",
        "finite sampled histories",
        "refine and challenge predictions",
    ),
    (
        "Reconstruction",
        "THEIA inverse_graph_id",
        "identifiable families",
        "reconstruct and expose ambiguity",
    ),
    (
        "Observers",
        "GENESIS grain",
        "declared information ports",
        "select distinguishing probes",
    ),
    (
        "Work",
        "THEIA resultant",
        "operational activity",
        "account for source, load and reset",
    ),
    (
        "Clocks",
        "ARCHĒ phase_and_semiconjugacy",
        "recorded schedules",
        "test clock conventions",
    ),
    (
        "Geometry",
        "GENESIS lanes 5–7",
        "graph and field controls",
        "measure independent rulers",
    ),
    (
        "Composition",
        "ARCHĒ lifters / gluing",
        "checked interfaces",
        "compose and compare to flat steps",
    ),
    (
        "Computation",
        "THEIA compiler / ARCHĒ machines",
        "bounded inputs",
        "compare decoded and symbolic outputs",
    ),
    (
        "Discovery",
        "GENESIS architecture / THEIA solvers",
        "declared grammar",
        "directed and open searches",
    ),
    (
        "Acceleration",
        "ARCHĒ and THEIA steppers",
        "backend specific",
        "benchmark batches, parity and fallback",
    ),
]
PLAN.append(
    ("Mobile memory", "Theory quadrature carrier", "six-channel ring", "carrier.verify")
)


PLAN.append(
    (
        "History transfer",
        "Theory Drift",
        "13-site unforced ring",
        "history_transfer.verify",
    )
)


def owners():
    import os

    from .inventory import PILOT

    os.environ["ATLAS_NO_ORGANISM"] = "1"
    for p in (ROOT, PILOT):
        if str(p) not in sys.path:
            sys.path.insert(0, str(p))


RUN = {
    "T02": ("history_transfer", "verify"),
    "E14": ("challenge", "verify"),
    "E15": ("batches", "verify"),
    "E13": ("machine", "verify"),
    "E12": ("assembly", "verify"),
    "E11": ("relationships", "verify"),
    "E10": ("clocks", "verify"),
    "E09": ("accounting", "verify"),
    "E08": ("observers", "verify"),
    "E07": ("tomography", "verify"),
    "E06": ("quotients", "verify"),
    "E05": ("tracking", "verify"),
    "E04": ("microscope", "verify"),
    "E03": ("stability", "verify"),
    "T01": ("carrier", "verify"),
    "E01": ("response", "verify"),
    "E02": ("polarization", "verify"),
}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def code():
    return {
        p.name: sha(p)
        for p in sorted(HERE.iterdir())
        if p.is_file()
        and p.suffix in (".py", ".json", ".sha256", ".js", ".html", ".css")
    }


LIMITS = {
    "T02": (
        "all 32640 pairs vs integer owner",
        "Initial sites excluded, three-tick observation window",
    ),
    "E14": (
        "reflection family and held-out validations",
        "Designed field, finite-window resets, no automatic force inference",
    ),
    "E15": (
        "reference parity, checkpoint and device audit",
        "CUDA only when idle, fixed synchronous autonomous f32",
    ),
    "E13": (
        "bounded parity, FSM truth table and exact counter",
        "Supplied power, reset and strobe for compiled parity",
    ),
    "E12": (
        "interval containment, 16-tick f32 to f64 comparison",
        "Synchronous positive forward port bindings only",
    ),
    "E11": (
        "numerical closure, ruler and multiprobe challenge",
        "Relaxed degree. Finite giant component fits do not establish dimension.",
    ),
    "E10": (
        "bounded rational event schedules and observed cycles",
        "Sample-and-hold uses supplied phase and storage",
    ),
    "E09": (
        "f64 variation and Q24 on f32 projections",
        "No external energy equivalence, one-way load",
    ),
    "E08": (
        "finite version space and held-out travel",
        "Physical sensor supplied, experiment design external",
    ),
    "E07": (
        "exact positive probes and recorded episodes",
        "Distinct pole and scalar minor oracles have stronger access than physical ports",
    ),
    "E06": (
        "finite sign table and f64 held-out rings",
        "Equal-amplitude recurrent glyphs only. No additive momentum assumed.",
    ),
    "E05": (
        "sampled support and exact finite nerve control",
        "4-neighbor segmentation, one king move association, identities stop at ambiguity",
    ),
    "E04": (
        "exact planted twin and f64 encounter replay",
        "Edge deletion differs from a source clamp. Pooling includes threshold effects.",
    ),
    "E01": (
        "one-sided derivative and matched f64 trials",
        "No identity assigned after loss of the four-site motif",
    ),
    "E02": (
        "rational spot check and sampled f64 recovery",
        "Prepared active branch only. No spatial winding",
    ),
    "E03": (
        "rational boxes and row bounds with f64 trials",
        "No transfer from positive boxes to signed systems",
    ),
    "T01": (
        "two rational steps and finite f64 trials",
        "Transported polarization does not establish steering",
    ),
}


def owner_hashes():
    out = {}
    for name, m in tuple(sys.modules.items()):
        if name.startswith(
            (
                "tools.atlas_tools.theia",
                "tools.atlas_tools.recovered",
                "geodesic_campaign",
                "arche_dynamics",
            )
        ) and getattr(m, "__file__", None):
            from pathlib import Path

            p = Path(m.__file__).resolve()
            if p.is_relative_to(ROOT):
                out[p.relative_to(ROOT).as_posix()] = sha(p)
    return out


def ledger(folder=STORE):
    rows = []
    stamp = code()
    current = {}

    def changed(f, h):
        p = (ROOT / f).resolve()
        if not p.is_relative_to(ROOT):
            return True
        if f not in current:
            current[f] = sha(p) if p.is_file() else None
        return current[f] is not None and current[f] != h

    for i, (label, owner, scope, action) in enumerate(PLAN, 1):
        key = f"E{i:02}" if i <= 15 else f"T{i - 15:02}"
        path = folder / (key + ".json")
        row = {
            "id": key,
            "mechanism": label,
            "owner": owner,
            "scope": scope,
            "action": action,
            "entry": RUN.get(key),
            "status": "pending",
        }
        if key in RUN:
            evidence, gap = LIMITS[key]
            row.update(
                evidence=evidence,
                gap=gap,
                surface=["api", "batch", "research.html#" + key],
                tests="python -B -O -m unittest discover -s geodesic -t .",
                status="implemented",
                command=f"python -B -O -X utf8 -m genesis_dynamics.lab.bench {key}",
            )
        if path.exists():
            rec = json.loads(path.read_text())
            if rec["id"] == key and rec["pin"] == PIN and key in RUN:
                row.update(
                    status="recheck"
                    if any(
                        rec["source"].get(f) != h
                        for f, h in stamp.items()
                        if not f.startswith("test_")
                        and f.endswith((".py", ".json", ".sha256"))
                    )
                    or any(
                        changed(f, h) for f, h in rec.get("owner_inputs", {}).items()
                    )
                    else "receipt",
                    receipt=path.name,
                    sha256=sha(path),
                )
        rows.append(row)
    return rows


def default(x):
    from fractions import Fraction

    if isinstance(x, Fraction):
        return str(x)
    if isinstance(x, np.ndarray):
        return x.tolist()
    if isinstance(x, np.generic):
        return x.item()
    raise TypeError(type(x).__name__)


def execute(key, folder=STORE):
    module, func = RUN[key]
    folder.mkdir(parents=True, exist_ok=True)
    stamp = code()
    t = time.perf_counter()
    data = getattr(importlib.import_module("." + module, __package__), func)()
    require(stamp == code(), "source changed during protocol")
    record = {
        "id": key,
        "pin": PIN,
        "source": stamp,
        "owner_inputs": owner_hashes(),
        "python": sys.version,
        "numpy": np.__version__,
        "platform": platform.platform(),
        "elapsed": time.perf_counter() - t,
        "result": data,
    }
    raw = json.dumps(record, default=default, allow_nan=False, sort_keys=True)
    archive = folder / "runs"
    archive.mkdir(exist_ok=True)
    atomic(
        archive / (key + "-" + hashlib.sha256(raw.encode()).hexdigest()[:16] + ".json"),
        raw,
    )
    atomic(folder / (key + ".json"), raw)
    atomic(folder / "ledger.json", json.dumps(ledger(folder), indent=2))
    print(
        key,
        "receipt",
        folder / (key + ".json"),
        round(record["elapsed"], 3),
        "s",
        flush=True,
    )
    return record


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ids", nargs="*")
    parser.add_argument("--query", default="")
    parser.add_argument("--resume", action="store_true", help="Skip matching receipts")
    parser.add_argument("--all", action="store_true")
    a = parser.parse_args()
    if a.all:
        a.ids = [r["id"] for r in ledger()]
    if not a.ids:
        for row in ledger():
            if a.query.lower() in json.dumps(row).lower():
                print(
                    row["id"],
                    row["status"],
                    row["mechanism"],
                    row.get("command", row["action"]),
                )
    for key in a.ids:
        if key not in RUN:
            parser.error("No runnable protocol " + key)
        if a.resume and any(
            r["id"] == key and r["status"] == "receipt" for r in ledger()
        ):
            continue
        execute(key)


if __name__ == "__main__":
    main()
