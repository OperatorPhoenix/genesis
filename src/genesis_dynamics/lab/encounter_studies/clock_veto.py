"""Screen interpretation only. The veto concerns an inference, not the existence of motion."""

from fractions import Fraction

import numpy as np

from .fabric_freeze import ROOT, pinned, require


def growing_mode_veto(panel, *, rule, period, observable):
    if rule != "new128 negative" or period != 8 or observable != "source power center":
        return "unresolved"
    cert = pinned(
        ROOT / "work/geodesic_correspondence/sourcegrowth/audit.json",
        "1ef19611bcbca6cc08eb346260c507bc11011019595be5375f0d47285ac487c1",
    )
    rows = cert["rows"]
    for lam, i in zip(panel["multipliers"], (2, 0), strict=True):
        lo, hi = rows[i : i + 2]
        require(lo["orientation"] * hi["orientation"] == -1, "orientation")
        if not 1 < Fraction(lo["beta"]) < lam < Fraction(hi["beta"]):
            return "unresolved"
    # Empirical screen for this calibrated late window, not a general theorem.
    if panel["fractional_change_error"] < 0.1 and panel["residual_fraction"][-1] < 0.02:
        return "veto center-only recoil"
    return "unresolved"


def beat_controls(q):
    """Regress the same band with single-mode harmonics included as nuisance terms."""
    f, g = (
        [2.999036706824602, 2.6664655894852185]
        if q["i"] == 0
        else [2.99913798813848, 2.666711948801773]
    )
    a = np.array([row["data"] for row in q["logs"]])
    t = np.outer(np.arange(a.shape[1]), [f - g, f + g, 2 * f, 2 * g])
    design = np.column_stack([np.ones(len(t)), np.cos(t), np.sin(t)])
    y = a[:, :, 0]
    co = np.linalg.lstsq(
        design, np.stack([y[0], y[1], (y[2] - y[3]) / 2]).T, rcond=None
    )[0]
    return np.hypot(co[1], co[5]).tolist()
