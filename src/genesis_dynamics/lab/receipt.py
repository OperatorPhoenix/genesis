"""Publish local numerical observations separately from the curated claim registry."""

import hashlib
import json
import os
import sys
import tempfile

import numpy as np

from .kernel import HERE, PIN, ROOT


def atomic(path, text):
    with tempfile.NamedTemporaryFile(
        "w", encoding="utf8", dir=path.parent, delete=False
    ) as f:
        f.write(text)
    os.replace(f.name, path)


def publish(kind, data):
    folder = ROOT / "work" / "geodesic_lab"
    evidence = folder / "receipts"
    evidence.mkdir(parents=True, exist_ok=True)
    files = sorted(HERE.glob("*.py")) + [HERE / "recipes.json", HERE / "kernel.sha256"]
    data["environment"] = {
        "geodesic": PIN,
        "numpy": np.__version__,
        "python": sys.version.split()[0],
        "implementation": hashlib.sha256(
            b"".join(f.read_bytes() for f in files)
        ).hexdigest(),
        "precision": "float64",
    }
    if kind == "sweep":
        links = ["flux", "interference", "cooling"]
        summary = (
            "Interference sweep • "
            + str(len(data["results"]))
            + " records at 96 ticks. Inspect the finite observation window."
        )
    elif kind == "architectures":
        links = ["rolling", "square", "interference"]
        summary = f"Symmetric cubic search • {data['seeds']} seed classes, {len(data['hits'])} oriented witnesses across {data['wiring_count']} retained wirings."
    elif kind == "validate":
        links = ["rolling", "shield", "gears"]
        summary = f"Orbit replay • {len(data['orbits'])} cases, {data['orbits'][0]['ticks']} ticks per case. Includes initial-noise trials and compass census."
    else:
        links = ["square", "attraction"]
        s = data["square"]
        last = data["attraction"][-1]
        summary = f"Square Q at 128 (original / broken / mirror / broken) {[r['q128'] for r in s]}. Pair gap {last['pair_gap']:.5f} vs isolated {last['isolated_gap']:.5f} at {last['t']} ticks."
    data["entry"] = {"kind": kind, "links": links, "summary": summary}
    raw = json.dumps(
        data, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2
    )
    name = kind + "-" + hashlib.sha256(raw.encode()).hexdigest()[:16] + ".json"
    atomic(evidence / name, raw)
    entries = []
    for file in sorted(evidence.glob("*.json")):
        row = json.loads(file.read_text(encoding="utf8"))["entry"]
        entries.append(dict(row, file="receipts/" + file.name))
    atomic(
        folder / "lab_runs.js",
        "globalThis.labRuns=" + json.dumps(entries, ensure_ascii=True) + ";",
    )
    return data
