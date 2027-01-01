"""Standalone workspace & digest bindings for the GENESIS physics laboratory."""
from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any
import numpy as np

from .kernel import CACHE, HERE, PIN, PREFIX, ROOT  # noqa: F401

OUT = ROOT / "work" / "geodesic_lab" / "engine"
CAMP = OUT.parent / PREFIX
PILOT = ROOT


def digest(p: Path) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def convert(x: Any) -> Any:
    if isinstance(x, np.ndarray):
        return x.tolist()
    if isinstance(x, np.generic):
        return x.item()
    if isinstance(x, complex):
        return [x.real, x.imag]
    return str(x)
