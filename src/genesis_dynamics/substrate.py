"""Exact rational and float64 canonical saturating hypergraph substrate.

Strict 16-class B4 admission: refuses bool/np.bool_, NaN, +/-Inf, empty vectors,
ragged/non-1D shapes, and OL2 degree/multiplicity violations fail-closed.
Zero bare asserts, zero .limit_denominator.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import math
from typing import Sequence

import numpy as np

CANONICAL_G = Fraction(11, 32)
CANONICAL_G_L = Fraction(1, 2)
CANONICAL_A = Fraction(16, 11)
CANONICAL_TAU = Fraction(1, 1 << 20)


def admit_exact_scalar(value: object, name: str = "value") -> Fraction:
    """Convert int, Fraction, or finite real float to exact Fraction; refuse bool/NaN/Inf."""
    if isinstance(value, (bool, np.bool_)):
        raise TypeError(f"{name}: boolean values are refused")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, np.integer)):
        return Fraction(int(value), 1)
    if isinstance(value, (float, np.floating)):
        fv = float(value)
        if not math.isfinite(fv):
            raise ValueError(f"{name}: non-finite float refused ({fv!r})")
        return Fraction(fv)
    raise TypeError(f"{name}: unsupported scalar type {type(value).__name__}")


def admit_real_vector(
    vec: object, expected_len: int | None = None, name: str = "z", *, allow_empty: bool = False
) -> list[Fraction]:
    """Validate 1D finite non-empty real vector and convert to exact Fractions without rounding."""
    if isinstance(vec, (str, bytes, dict)):
        raise TypeError(f"{name}: expected 1D real sequence, got {type(vec).__name__}")
    if isinstance(vec, np.ndarray):
        if vec.ndim != 1:
            raise ValueError(f"{name}: expected 1D array, got shape {vec.shape}")
        if vec.dtype == np.bool_:
            raise TypeError(f"{name}: boolean array refused")
        raw_items = vec.tolist()
    elif isinstance(vec, Sequence):
        raw_items = list(vec)
    else:
        raise TypeError(f"{name}: expected sequence or 1D numpy array")
    if not allow_empty and len(raw_items) == 0:
        raise ValueError(f"{name}: empty vector refused")
    if expected_len is not None and len(raw_items) != expected_len:
        raise ValueError(f"{name}: expected length {expected_len}, got {len(raw_items)}")
    return [admit_exact_scalar(v, f"{name}[{idx}]") for idx, v in enumerate(raw_items)]


def admit_f64_vector(
    vec: object, expected_len: int | None = None, name: str = "z", *, allow_empty: bool = False
) -> np.ndarray:
    """Validate 1D finite non-empty float64 vector; refuse bool, ragged, non-1D, NaN, and Inf."""
    if isinstance(vec, (str, bytes, dict)):
        raise TypeError(f"{name}: expected 1D real sequence, got {type(vec).__name__}")
    if isinstance(vec, np.ndarray):
        if vec.ndim != 1:
            raise ValueError(f"{name}: expected 1D array, got shape {vec.shape}")
        if vec.dtype == np.bool_:
            raise TypeError(f"{name}: boolean array refused")
        arr = np.asarray(vec, dtype=np.float64)
    elif isinstance(vec, Sequence):
        for idx, item in enumerate(vec):
            if isinstance(item, (bool, np.bool_)):
                raise TypeError(f"{name}[{idx}]: boolean element refused")
            if isinstance(item, (list, tuple, np.ndarray, dict, str, bytes)):
                raise ValueError(f"{name}[{idx}]: nested/ragged element refused")
        arr = np.asarray([float(x) for x in vec], dtype=np.float64)
    else:
        raise TypeError(f"{name}: expected sequence or 1D numpy array")
    if not allow_empty and arr.size == 0:
        raise ValueError(f"{name}: empty vector refused")
    if expected_len is not None and arr.shape != (expected_len,):
        raise ValueError(f"{name}: expected length {expected_len}, got shape {arr.shape}")
    if not np.all(np.isfinite(arr)):
        raise ValueError(f"{name}: non-finite entries refused")
    return arr


def audit_ol2(
    n_coords: int,
    incoming: Sequence[Sequence[tuple[int, int, Sequence[int]]]],
    *,
    max_deg_in: int = 64,
    max_mult: int = 8,
    max_arity: int = 3,
) -> dict:
    """Strict OL2 hypergraph schema auditor."""
    if isinstance(n_coords, (bool, np.bool_)) or not isinstance(n_coords, int) or n_coords <= 0:
        raise ValueError("n_coords must be a positive integer")
    if len(incoming) != n_coords:
        raise ValueError(f"incoming length {len(incoming)} != n_coords {n_coords}")
    total_terms = 0
    max_seen_deg = 0
    max_seen_coalesced = 0
    for row_idx, row in enumerate(incoming):
        if len(row) > max_deg_in:
            raise ValueError(f"row {row_idx}: deg_in={len(row)} exceeds OL2 cap {max_deg_in}")
        max_seen_deg = max(max_seen_deg, len(row))
        coalesced: dict[tuple[int, ...], int] = defaultdict(int)
        for term in row:
            if len(term) != 3:
                raise ValueError(f"row {row_idx}: term must be (sign, mult, factors)")
            sign, mult, factors = term
            if isinstance(sign, (bool, np.bool_)) or sign not in (-1, 0, 1):
                raise ValueError(f"row {row_idx}: invalid sign {sign!r}")
            if isinstance(mult, (bool, np.bool_)) or not isinstance(mult, int) or not (1 <= mult <= max_mult):
                raise ValueError(f"row {row_idx}: invalid multiplicity {mult!r}")
            fac_tuple = tuple(factors)
            if not (1 <= len(fac_tuple) <= max_arity):
                raise ValueError(f"row {row_idx}: invalid arity {len(fac_tuple)}")
            for f in fac_tuple:
                if isinstance(f, (bool, np.bool_)) or not isinstance(f, int) or not (0 <= f < n_coords):
                    raise ValueError(f"row {row_idx}: factor index {f!r} out of range [0, {n_coords})")
            key = tuple(sorted(fac_tuple))
            coalesced[key] += mult
            if coalesced[key] > max_mult:
                raise ValueError(
                    f"row {row_idx}: coalesced multiplicity {coalesced[key]} > {max_mult} for tuple {key}"
                )
            max_seen_coalesced = max(max_seen_coalesced, coalesced[key])
            total_terms += 1
    return {
        "ok": True,
        "n_coords": n_coords,
        "total_terms": total_terms,
        "max_deg_in": max_seen_deg,
        "max_coalesced_mult": max_seen_coalesced,
    }


def shrink_tau_exact(y: Fraction, tau: Fraction = CANONICAL_TAU) -> Fraction:
    """Exact soft-threshold shrinkage shrink_tau(y)."""
    yv = admit_exact_scalar(y, "y")
    tv = admit_exact_scalar(tau, "tau")
    if tv < 0:
        raise ValueError("tau must be non-negative")
    if yv > tv:
        return yv - tv
    if yv < -tv:
        return yv + tv
    return Fraction(0, 1)


def step_exact(
    incoming: Sequence[Sequence[tuple[int, int, Sequence[int]]]],
    z: Sequence[object],
    u: Sequence[object] | None = None,
    *,
    g: Fraction = CANONICAL_G,
    g_l: Fraction = CANONICAL_G_L,
    tau: Fraction = CANONICAL_TAU,
    enforce_ol2: bool = True,
) -> list[Fraction]:
    """Single synchronous exact-Fraction saturating hypergraph step."""
    n = len(incoming)
    if enforce_ol2:
        audit_ol2(n, incoming)
    zv = admit_real_vector(z, expected_len=n, name="z")
    uv = [Fraction(0, 1)] * n if u is None else admit_real_vector(u, expected_len=n, name="u")
    gv = admit_exact_scalar(g, "g")
    glv = admit_exact_scalar(g_l, "g_l")
    tv = admit_exact_scalar(tau, "tau")
    if gv < 0 or glv <= 0 or tv < 0:
        raise ValueError("require g >= 0, g_l > 0, tau >= 0")

    out: list[Fraction] = []
    for i, row in enumerate(incoming):
        s_sum = Fraction(0, 1)
        d_sum = Fraction(0, 1)
        for sign, mult, factors in row:
            prod = Fraction(1, 1)
            for idx in factors:
                prod *= zv[idx]
            if sign != 0:
                s_sum += sign * mult * prod
            d_sum += mult * abs(prod)
        target = (uv[i] + gv * s_sum) / (glv + abs(uv[i]) + gv * d_sum)
        out.append(shrink_tau_exact(target, tv))
    return out


def step_f64(
    incoming: Sequence[Sequence[tuple[int, int, Sequence[int]]]],
    z: object,
    u: object | None = None,
    *,
    g: float = float(CANONICAL_G),
    g_l: float = float(CANONICAL_G_L),
    tau: float = float(CANONICAL_TAU),
    enforce_ol2: bool = True,
) -> np.ndarray:
    """Single synchronous float64 saturating hypergraph step with strict B4 admission."""
    n = len(incoming)
    if enforce_ol2:
        audit_ol2(n, incoming)
    zv = admit_f64_vector(z, expected_len=n, name="z")
    uv = np.zeros(n, dtype=np.float64) if u is None else admit_f64_vector(u, expected_len=n, name="u")
    for pname, pval in (("g", g), ("g_l", g_l), ("tau", tau)):
        if isinstance(pval, (bool, np.bool_)):
            raise TypeError(f"{pname}: boolean scalar refused")
        if not isinstance(pval, (int, float, np.integer, np.floating)):
            raise TypeError(f"{pname}: unsupported scalar type {type(pval).__name__}")
    gf, glf, tf = float(g), float(g_l), float(tau)
    if not (math.isfinite(gf) and math.isfinite(glf) and math.isfinite(tf)) or gf < 0 or glf <= 0 or tf < 0:
        raise ValueError("require finite g >= 0, g_l > 0, tau >= 0")

    out = np.zeros(n, dtype=np.float64)
    for i, row in enumerate(incoming):
        s_sum = 0.0
        d_sum = 0.0
        for sign, mult, factors in row:
            prod = 1.0
            for idx in factors:
                prod *= float(zv[idx])
            if sign != 0:
                s_sum += sign * mult * prod
            d_sum += mult * abs(prod)
        y = (float(uv[i]) + gf * s_sum) / (glf + abs(float(uv[i])) + gf * d_sum)
        if y > tf:
            out[i] = y - tf
        elif y < -tf:
            out[i] = y + tf
        else:
            out[i] = 0.0
    return out
