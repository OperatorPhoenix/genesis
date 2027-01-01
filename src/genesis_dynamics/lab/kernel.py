"""Standalone reference kernel bindings for the GENESIS interactive physics laboratory."""
from __future__ import annotations

import os
from pathlib import Path
import tempfile

from ._reference import arche_engine as law  # noqa: F401
from ._reference import observables as obs  # noqa: F401

HERE = Path(__file__).resolve().parent
PIN = "3da59e796c4914e5b4218baac1a5c3c94bf065cd"
PREFIX = "relic/docs/working/geodesic_campaign/"
ROOT = Path(os.environ.get("GENESIS_LAB_WORKSPACE", Path(tempfile.gettempdir()) / "genesis_lab_workspace"))
CACHE = ROOT / "work" / "geodesic_lab" / PIN
