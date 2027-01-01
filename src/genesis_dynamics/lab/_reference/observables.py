"""relic/docs/working/geodesic_campaign/harness/observables.py -- Strictly Post-Hoc Observer & Artifact Decomposition Suite.

NEVER feeds back into dynamics and NEVER mutates caller trajectory arrays.
Provides:
  - Periodic wrap-aware circular mean / unwrapped tracking AND connected-component segmentation
    on 1D and 2D lattices (supports single-species and multi-species fields via channel selection).
  - Single-structure observables: center of mass X(t), peak location, left/right (or radial)
    support edges, width / FWHM, total L1/L2 activity ("mass"), internal dipole / polarization
    vector, and shape correlation (identity persistence vs t=0 template).
  - Two-structure separation metrics: R(t), Delta R(t), Delta^2 R(t), plus explicit artifact
    decomposition: facing-edge motion vs outer-edge motion, rigid translation vs centroid-only shift,
    inter-structure bridge activity (min activity at midpoint), and matched isolated-control subtraction.
  - Trajectory morphology classification matching the ledger taxonomy.

Strictly CPU-only, pure stdlib + NumPy, and `-B -O`-safe (zero bare `assert`s).
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any, Sequence

import numpy as np

from .arche_engine import check_invariant

MORPHOLOGY_CLASSES: tuple[str, ...] = (
    "extinction",
    "static_pinning",
    "expansion",
    "oscillation",
    "translation",
    "fragmentation",
    "merger",
    "irregular",
)


# ---------------------------------------------------------------------------
# Spatial Field Reduction & Periodic Geometry Helpers
# ---------------------------------------------------------------------------


def extract_activity_and_signed(
    field: np.ndarray,
    *,
    ndim: int,
    channel: int | str = "norm",
) -> tuple[np.ndarray, np.ndarray]:
    """Return `(activity >= 0, signed_field)` of shape `spatial_shape` from a single snapshot.

    Parameters
    ----------
    field : np.ndarray
        Either shape `(*spatial_shape,)` (single-species) or `(*spatial_shape, n_species)`.
    ndim : int
        Spatial dimension (`1` or `2`).
    channel : int | {"norm", "l1", "sum"}
        How to reduce multi-species fields to a scalar activity density.
    """
    arr = np.asarray(field, dtype=np.float64)
    if arr.ndim == ndim:
        return np.abs(arr), arr
    check_invariant(
        arr.ndim == ndim + 1,
        "OBS-FIELD-NDIM",
        f"Expected field ndim {ndim} or {ndim + 1}, got {arr.ndim} with shape {arr.shape}",
    )
    if isinstance(channel, int):
        ch = arr[..., channel]
        return np.abs(ch), ch
    if channel == "norm":
        act = np.sqrt(np.sum(arr * arr, axis=-1))
        sgn = arr[..., 0]
        return act, sgn
    if channel == "l1":
        act = np.sum(np.abs(arr), axis=-1)
        sgn = np.sum(arr, axis=-1)
        return act, sgn
    if channel == "sum":
        sgn = np.sum(arr, axis=-1)
        return np.abs(sgn), sgn
    raise ValueError(f"Unsupported channel reducer: {channel!r}")


def wrap_delta(delta: float | np.ndarray, length: float, periodic: bool) -> float | np.ndarray:
    """Shortest signed displacement on a ring of size `length` (in `[-L/2, L/2)`), or raw delta if non-periodic."""
    if not periodic:
        return delta
    return ((delta + 0.5 * length) % length) - 0.5 * length


def circular_mean_1d(weights: np.ndarray, periodic: bool = True) -> tuple[float, float]:
    """Return `(position, concentration)` on `[0, L)` for non-negative 1D weights."""
    w = np.asarray(weights, dtype=np.float64)
    L = int(w.shape[0])
    total = float(np.sum(w))
    if total <= 0.0:
        return float("nan"), 0.0
    xs = np.arange(L, dtype=np.float64)
    if not periodic:
        return float(np.dot(xs, w) / total), 1.0
    theta = (2.0 * np.pi / float(L)) * xs
    c = float(np.dot(w, np.cos(theta)))
    s = float(np.dot(w, np.sin(theta)))
    conc = float(np.hypot(c, s) / total)
    ang = float(np.arctan2(s, c))
    if ang < 0.0:
        ang += 2.0 * np.pi
    pos = ang * float(L) / (2.0 * np.pi)
    return pos, conc


def unwrap_positions_1d(positions: np.ndarray, length: float, periodic: bool = True) -> np.ndarray:
    """Unwrap a 1D position trajectory across periodic boundaries."""
    pos = np.asarray(positions, dtype=np.float64)
    out = pos.copy()
    if not periodic or pos.size <= 1:
        return out
    for t in range(1, pos.size):
        if np.isnan(pos[t]) or np.isnan(out[t - 1]):
            continue
        prev_mod = out[t - 1] % length
        step = float(wrap_delta(pos[t] - prev_mod, length, True))
        out[t] = out[t - 1] + step
    return out


def unwrap_positions_2d(
    positions: np.ndarray,
    shape: tuple[int, int],
    periodic: bool = True,
) -> np.ndarray:
    """Unwrap a `(T, 2)` trajectory `(y, x)` across 2D torus boundaries."""
    pos = np.asarray(positions, dtype=np.float64)
    out = pos.copy()
    if not periodic or pos.shape[0] <= 1:
        return out
    out[:, 0] = unwrap_positions_1d(pos[:, 0], float(shape[0]), True)
    out[:, 1] = unwrap_positions_1d(pos[:, 1], float(shape[1]), True)
    return out


# ---------------------------------------------------------------------------
# Connected-Component Segmentation (Periodic-Aware 1D & 2D)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Component1D:
    comp_id: int
    sites: np.ndarray          # integer indices in [0, L)
    size: int
    mass_l1: float
    mass_l2: float
    com: float                 # circular mean in [0, L)
    concentration: float
    peak_pos: int
    peak_val: float
    left_edge: float           # unwrapped coordinate <= com
    right_edge: float          # unwrapped coordinate >= com
    left_halfmax_edge: float   # unwrapped sub-site half-max left edge <= com
    right_halfmax_edge: float  # unwrapped sub-site half-max right edge >= com
    width_support: float       # right_edge - left_edge + 1
    fwhm: float                # right_halfmax_edge - left_halfmax_edge
    radius_gyration: float
    dipole: float              # signed asymmetry / polarization (sum rel_x * signed_val / mass_l1)
    skew_asymmetry: float      # (mass_right - mass_left) / mass_l1


def _halfmax_edges_1d(
    act: np.ndarray,
    com: float,
    peak_val: float,
    periodic: bool,
    support_offsets: np.ndarray,
    support_sites: np.ndarray,
) -> tuple[float, float]:
    """Compute sub-site half-maximum left and right edges relative to `com`."""
    half = 0.5 * peak_val
    hm_mask = act[support_sites] >= half
    if not bool(np.any(hm_mask)):
        return com, com
    hm_offs = support_offsets[hm_mask]
    left_off = float(np.min(hm_offs))
    right_off = float(np.max(hm_offs))
    # Linear interpolation to immediate outer neighbor for sub-site accuracy
    L = act.shape[0]
    left_site = int(np.round(com + left_off))
    right_site = int(np.round(com + right_off))
    left_edge = com + left_off
    right_edge = com + right_off

    def _val(idx: int) -> float:
        if periodic:
            return float(act[idx % L])
        if 0 <= idx < L:
            return float(act[idx])
        return 0.0

    v_in_l = _val(left_site)
    v_out_l = _val(left_site - 1)
    if v_in_l >= half > v_out_l and (v_in_l - v_out_l) > 1e-15:
        frac = (v_in_l - half) / (v_in_l - v_out_l)
        left_edge = float(left_site) - frac

    v_in_r = _val(right_site)
    v_out_r = _val(right_site + 1)
    if v_in_r >= half > v_out_r and (v_in_r - v_out_r) > 1e-15:
        frac = (v_in_r - half) / (v_in_r - v_out_r)
        right_edge = float(right_site) + frac

    return left_edge, right_edge


def segment_components_1d(
    field: np.ndarray,
    *,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
    min_size: int = 1,
) -> list[Component1D]:
    """Segment active connected components on a 1D lattice above `threshold` (sorted by descending L1 mass)."""
    act, sgn = extract_activity_and_signed(field, ndim=1, channel=channel)
    L = int(act.shape[0])
    mask = act >= float(threshold)
    visited = np.zeros(L, dtype=np.bool_)
    comps: list[Component1D] = []

    for start in range(L):
        if not mask[start] or visited[start]:
            continue
        q: deque[int] = deque([start])
        visited[start] = True
        members: list[int] = []
        while q:
            u = q.popleft()
            members.append(u)
            for nb in (u - 1, u + 1):
                if periodic:
                    nb_w = nb % L
                else:
                    if nb < 0 or nb >= L:
                        continue
                    nb_w = nb
                if mask[nb_w] and not visited[nb_w]:
                    visited[nb_w] = True
                    q.append(nb_w)
        if len(members) < min_size:
            continue
        sites = np.array(sorted(members), dtype=np.int32)
        w = np.zeros(L, dtype=np.float64)
        w[sites] = act[sites]
        com, conc = circular_mean_1d(w, periodic=periodic)
        vals = act[sites]
        mass_l1 = float(np.sum(vals))
        mass_l2 = float(np.sqrt(np.sum(vals * vals)))
        pk_local = int(np.argmax(vals))
        peak_pos = int(sites[pk_local])
        peak_val = float(vals[pk_local])

        # Compute signed offsets relative to `com` in [-L/2, L/2)
        rel_offs = np.asarray(wrap_delta(sites.astype(np.float64) - com, float(L), periodic), dtype=np.float64)
        left_edge = com + float(np.min(rel_offs))
        right_edge = com + float(np.max(rel_offs))
        l_hm, r_hm = _halfmax_edges_1d(act, com, peak_val, periodic, rel_offs, sites)
        width_sup = float(right_edge - left_edge + 1.0)
        fwhm = float(max(0.0, r_hm - l_hm))
        rg = float(np.sqrt(np.sum(vals * (rel_offs ** 2)) / max(mass_l1, 1e-30)))
        dipole = float(np.sum(rel_offs * sgn[sites]) / max(mass_l1, 1e-30))
        m_right = float(np.sum(vals[rel_offs > 0.0]))
        m_left = float(np.sum(vals[rel_offs < 0.0]))
        skew_asym = (m_right - m_left) / max(mass_l1, 1e-30)

        comps.append(
            Component1D(
                comp_id=len(comps),
                sites=sites,
                size=int(sites.size),
                mass_l1=mass_l1,
                mass_l2=mass_l2,
                com=com,
                concentration=conc,
                peak_pos=peak_pos,
                peak_val=peak_val,
                left_edge=left_edge,
                right_edge=right_edge,
                left_halfmax_edge=l_hm,
                right_halfmax_edge=r_hm,
                width_support=width_sup,
                fwhm=fwhm,
                radius_gyration=rg,
                dipole=dipole,
                skew_asymmetry=skew_asym,
            )
        )

    comps.sort(key=lambda c: c.mass_l1, reverse=True)
    return comps


@dataclass(frozen=True)
class Component2D:
    comp_id: int
    coords: np.ndarray         # shape (K, 2) of (y, x)
    size: int
    mass_l1: float
    mass_l2: float
    com: tuple[float, float]   # (y_com, x_com)
    concentration: tuple[float, float]
    peak_pos: tuple[int, int]
    peak_val: float
    radius_max: float          # max support distance from com
    radius_gyration: float
    fwhm_radius: float         # mean radial half-max extent
    dipole: tuple[float, float]


def segment_components_2d(
    field: np.ndarray,
    *,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
    connectivity: int = 4,
    min_size: int = 1,
) -> list[Component2D]:
    """Segment active connected components on a 2D lattice above `threshold` (sorted by descending L1 mass)."""
    act, sgn = extract_activity_and_signed(field, ndim=2, channel=channel)
    Ly, Lx = int(act.shape[0]), int(act.shape[1])
    mask = act >= float(threshold)
    visited = np.zeros((Ly, Lx), dtype=np.bool_)
    if connectivity == 8:
        nbrs = ((-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1))
    else:
        nbrs = ((-1, 0), (1, 0), (0, -1), (0, 1))

    comps: list[Component2D] = []
    active_pts = np.argwhere(mask)
    for pt in active_pts:
        sy, sx = int(pt[0]), int(pt[1])
        if visited[sy, sx]:
            continue
        q: deque[tuple[int, int]] = deque([(sy, sx)])
        visited[sy, sx] = True
        members: list[tuple[int, int]] = []
        while q:
            cy, cx = q.popleft()
            members.append((cy, cx))
            for dy, dx in nbrs:
                ny, nx = cy + dy, cx + dx
                if periodic:
                    ny %= Ly
                    nx %= Lx
                else:
                    if ny < 0 or ny >= Ly or nx < 0 or nx >= Lx:
                        continue
                if mask[ny, nx] and not visited[ny, nx]:
                    visited[ny, nx] = True
                    q.append((ny, nx))
        if len(members) < min_size:
            continue
        coords = np.array(members, dtype=np.int32)
        ys = coords[:, 0]
        xs = coords[:, 1]
        vals = act[ys, xs]
        mass_l1 = float(np.sum(vals))
        mass_l2 = float(np.sqrt(np.sum(vals * vals)))

        # Marginal 1D circular means along Y and X
        wy = np.zeros(Ly, dtype=np.float64)
        wx = np.zeros(Lx, dtype=np.float64)
        np.add.at(wy, ys, vals)
        np.add.at(wx, xs, vals)
        y_com, y_conc = circular_mean_1d(wy, periodic=periodic)
        x_com, x_conc = circular_mean_1d(wx, periodic=periodic)

        pk_idx = int(np.argmax(vals))
        peak_pos = (int(ys[pk_idx]), int(xs[pk_idx]))
        peak_val = float(vals[pk_idx])

        dy_rel = np.asarray(wrap_delta(ys.astype(np.float64) - y_com, float(Ly), periodic), dtype=np.float64)
        dx_rel = np.asarray(wrap_delta(xs.astype(np.float64) - x_com, float(Lx), periodic), dtype=np.float64)
        r_rel = np.hypot(dy_rel, dx_rel)
        r_max = float(np.max(r_rel)) if r_rel.size > 0 else 0.0
        rg = float(np.sqrt(np.sum(vals * (r_rel ** 2)) / max(mass_l1, 1e-30)))
        hm_mask = vals >= 0.5 * peak_val
        fwhm_r = float(np.max(r_rel[hm_mask])) if bool(np.any(hm_mask)) else 0.0
        svals = sgn[ys, xs]
        dip_y = float(np.sum(dy_rel * svals) / max(mass_l1, 1e-30))
        dip_x = float(np.sum(dx_rel * svals) / max(mass_l1, 1e-30))

        comps.append(
            Component2D(
                comp_id=len(comps),
                coords=coords,
                size=int(coords.shape[0]),
                mass_l1=mass_l1,
                mass_l2=mass_l2,
                com=(y_com, x_com),
                concentration=(y_conc, x_conc),
                peak_pos=peak_pos,
                peak_val=peak_val,
                radius_max=r_max,
                radius_gyration=rg,
                fwhm_radius=fwhm_r,
                dipole=(dip_y, dip_x),
            )
        )

    comps.sort(key=lambda c: c.mass_l1, reverse=True)
    return comps


# ---------------------------------------------------------------------------
# Shape Correlation (Shift-Aligned Identity Persistence)
# ---------------------------------------------------------------------------


def _cosine_corr(a: np.ndarray, b: np.ndarray) -> float:
    na = float(np.linalg.norm(a))
    nb = float(np.linalg.norm(b))
    if na <= 1e-15 or nb <= 1e-15:
        return 0.0
    return float(np.dot(a.ravel(), b.ravel()) / (na * nb))


def _subpixel_shift_1d(arr: np.ndarray, shift: float, periodic: bool = True) -> np.ndarray:
    """Linear-interpolated shift of a 1D array by `shift` sites (`out[x] = arr[x - shift]`)."""
    L = int(arr.shape[0])
    xs = np.arange(L, dtype=np.float64) - shift
    if periodic:
        x0 = np.floor(xs).astype(np.intp)
        frac = xs - x0
        return (1.0 - frac) * arr[x0 % L] + frac * arr[(x0 + 1) % L]
    return np.interp(xs, np.arange(L, dtype=np.float64), arr, left=0.0, right=0.0)


def shape_correlation_1d(
    template: np.ndarray,
    current: np.ndarray,
    shift: float,
    *,
    periodic: bool = True,
) -> tuple[float, float, int]:
    """Return `(aligned_cosine_corr, best_integer_shift_corr, best_integer_shift)`.

    `shift` is the estimated displacement `X(t) - X(0)` of the structure.
    """
    shifted_tpl = _subpixel_shift_1d(template, shift, periodic=periodic)
    aligned_corr = _cosine_corr(shifted_tpl, current)
    L = int(template.shape[0])
    na = float(np.linalg.norm(template))
    nb = float(np.linalg.norm(current))
    if na <= 1e-15 or nb <= 1e-15:
        return 0.0, 0.0, 0
    if periodic:
        # FFT circular cross-correlation: xcorr[k] = sum_x template[x - k] * current[x]
        ft = np.fft.rfft(template)
        fc = np.fft.rfft(current)
        cc = np.fft.irfft(np.conj(ft) * fc, n=L) / (na * nb)
        best_k = int(np.argmax(cc))
        best_val = float(cc[best_k])
        if best_k > L // 2:
            best_k -= L
        return aligned_corr, best_val, best_k
    best_val = -1.0
    best_k = 0
    for k in range(-(L - 1), L):
        st = _subpixel_shift_1d(template, float(k), periodic=False)
        c = _cosine_corr(st, current)
        if c > best_val:
            best_val = c
            best_k = k
    return aligned_corr, best_val, best_k


def shape_correlation_2d(
    template: np.ndarray,
    current: np.ndarray,
    shift_yx: tuple[float, float],
    *,
    periodic: bool = True,
) -> tuple[float, float]:
    """Return `(aligned_cosine_corr, best_periodic_xcorr)` on a 2D lattice."""
    sy, sx = int(round(shift_yx[0])), int(round(shift_yx[1]))
    if periodic:
        shifted = np.roll(template, shift=(sy, sx), axis=(0, 1))
    else:
        shifted = np.zeros_like(template)
        Ly, Lx = template.shape
        y_src = slice(max(0, -sy), min(Ly, Ly - sy))
        y_dst = slice(max(0, sy), min(Ly, Ly + sy))
        x_src = slice(max(0, -sx), min(Lx, Lx - sx))
        x_dst = slice(max(0, sx), min(Lx, Lx + sx))
        if y_src.start < y_src.stop and x_src.start < x_src.stop:
            shifted[y_dst, x_dst] = template[y_src, x_src]
    aligned = _cosine_corr(shifted, current)
    na = float(np.linalg.norm(template))
    nb = float(np.linalg.norm(current))
    if na <= 1e-15 or nb <= 1e-15:
        return 0.0, 0.0
    if periodic:
        ft = np.fft.rfft2(template)
        fc = np.fft.rfft2(current)
        cc = np.fft.irfft2(np.conj(ft) * fc, s=template.shape) / (na * nb)
        return aligned, float(np.max(cc))
    return aligned, aligned


# ---------------------------------------------------------------------------
# Single-Structure Trajectory Tracker (1D & 2D)
# ---------------------------------------------------------------------------


def track_single_structure_1d(
    traj: np.ndarray,
    *,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
) -> dict[str, Any]:
    """Track a single localized structure on a 1D trajectory `(T, L)` or `(T, L, S)`."""
    arr = np.asarray(traj, dtype=np.float64)
    T = int(arr.shape[0])
    L = int(arr.shape[1])

    com_circ = np.full(T, np.nan, dtype=np.float64)
    peak_pos = np.full(T, np.nan, dtype=np.float64)
    peak_val = np.zeros(T, dtype=np.float64)
    left_edge_rel = np.full(T, np.nan, dtype=np.float64)
    right_edge_rel = np.full(T, np.nan, dtype=np.float64)
    left_hm_rel = np.full(T, np.nan, dtype=np.float64)
    right_hm_rel = np.full(T, np.nan, dtype=np.float64)
    width_support = np.zeros(T, dtype=np.float64)
    fwhm = np.zeros(T, dtype=np.float64)
    mass_l1 = np.zeros(T, dtype=np.float64)
    mass_l2 = np.zeros(T, dtype=np.float64)
    dipole = np.zeros(T, dtype=np.float64)
    skew = np.zeros(T, dtype=np.float64)
    n_components = np.zeros(T, dtype=np.int32)
    shape_corr = np.zeros(T, dtype=np.float64)
    best_xcorr = np.zeros(T, dtype=np.float64)

    act0, _ = extract_activity_and_signed(arr[0], ndim=1, channel=channel)

    for t in range(T):
        act, _ = extract_activity_and_signed(arr[t], ndim=1, channel=channel)
        comps = segment_components_1d(arr[t], threshold=threshold, periodic=periodic, channel=channel)
        n_components[t] = len(comps)
        mass_l1[t] = float(np.sum(act))
        mass_l2[t] = float(np.sqrt(np.sum(act * act)))
        if len(comps) == 0:
            continue
        # Track component closest to previous CoM (or largest at t=0)
        if t == 0 or np.isnan(com_circ[t - 1]):
            c = comps[0]
        else:
            prev_x = com_circ[t - 1]
            c = min(comps, key=lambda item: abs(float(wrap_delta(item.com - prev_x, float(L), periodic))))
        com_circ[t] = c.com
        peak_pos[t] = float(c.peak_pos)
        peak_val[t] = c.peak_val
        left_edge_rel[t] = c.left_edge - c.com
        right_edge_rel[t] = c.right_edge - c.com
        left_hm_rel[t] = c.left_halfmax_edge - c.com
        right_hm_rel[t] = c.right_halfmax_edge - c.com
        width_support[t] = c.width_support
        fwhm[t] = c.fwhm
        dipole[t] = c.dipole
        skew[t] = c.skew_asymmetry

    com_unwrapped = unwrap_positions_1d(com_circ, float(L), periodic=periodic)
    left_edge = com_unwrapped + left_edge_rel
    right_edge = com_unwrapped + right_edge_rel
    left_hm = com_unwrapped + left_hm_rel
    right_hm = com_unwrapped + right_hm_rel

    x0 = com_unwrapped[0] if not np.isnan(com_unwrapped[0]) else 0.0
    for t in range(T):
        act, _ = extract_activity_and_signed(arr[t], ndim=1, channel=channel)
        if np.isnan(com_unwrapped[t]):
            shape_corr[t] = 0.0
            best_xcorr[t] = 0.0
        else:
            sc, bx, _ = shape_correlation_1d(act0, act, com_unwrapped[t] - x0, periodic=periodic)
            shape_corr[t] = sc
            best_xcorr[t] = bx

    vel = np.diff(com_unwrapped) if T >= 2 else np.zeros(0, dtype=np.float64)
    acc = np.diff(com_unwrapped, n=2) if T >= 3 else np.zeros(0, dtype=np.float64)
    net_disp = float(com_unwrapped[-1] - com_unwrapped[0]) if (T >= 1 and not np.isnan(com_unwrapped[-1]) and not np.isnan(com_unwrapped[0])) else 0.0

    return {
        "com_circ": com_circ,
        "com": com_unwrapped,
        "peak_pos": peak_pos,
        "peak_val": peak_val,
        "left_edge": left_edge,
        "right_edge": right_edge,
        "left_halfmax_edge": left_hm,
        "right_halfmax_edge": right_hm,
        "width_support": width_support,
        "fwhm": fwhm,
        "mass_l1": mass_l1,
        "mass_l2": mass_l2,
        "dipole": dipole,
        "skew_asymmetry": skew,
        "n_components": n_components,
        "shape_corr": shape_corr,
        "best_xcorr": best_xcorr,
        "velocity": vel,
        "acceleration": acc,
        "net_displacement": net_disp,
    }


def track_single_structure_2d(
    traj: np.ndarray,
    *,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
    connectivity: int = 4,
) -> dict[str, Any]:
    """Track a single localized structure on a 2D trajectory `(T, Ly, Lx)` or `(T, Ly, Lx, S)`."""
    arr = np.asarray(traj, dtype=np.float64)
    T = int(arr.shape[0])
    Ly, Lx = int(arr.shape[1]), int(arr.shape[2])

    com_circ = np.full((T, 2), np.nan, dtype=np.float64)
    peak_pos = np.full((T, 2), np.nan, dtype=np.float64)
    peak_val = np.zeros(T, dtype=np.float64)
    radius_max = np.zeros(T, dtype=np.float64)
    radius_gyration = np.zeros(T, dtype=np.float64)
    fwhm_radius = np.zeros(T, dtype=np.float64)
    mass_l1 = np.zeros(T, dtype=np.float64)
    mass_l2 = np.zeros(T, dtype=np.float64)
    dipole = np.zeros((T, 2), dtype=np.float64)
    n_components = np.zeros(T, dtype=np.int32)
    shape_corr = np.zeros(T, dtype=np.float64)
    best_xcorr = np.zeros(T, dtype=np.float64)

    act0, _ = extract_activity_and_signed(arr[0], ndim=2, channel=channel)

    for t in range(T):
        act, _ = extract_activity_and_signed(arr[t], ndim=2, channel=channel)
        comps = segment_components_2d(
            arr[t], threshold=threshold, periodic=periodic, channel=channel, connectivity=connectivity
        )
        n_components[t] = len(comps)
        mass_l1[t] = float(np.sum(act))
        mass_l2[t] = float(np.sqrt(np.sum(act * act)))
        if len(comps) == 0:
            continue
        if t == 0 or np.isnan(com_circ[t - 1, 0]):
            c = comps[0]
        else:
            py, px = com_circ[t - 1, 0], com_circ[t - 1, 1]
            c = min(
                comps,
                key=lambda item: float(
                    np.hypot(
                        wrap_delta(item.com[0] - py, float(Ly), periodic),
                        wrap_delta(item.com[1] - px, float(Lx), periodic),
                    )
                ),
            )
        com_circ[t, 0] = c.com[0]
        com_circ[t, 1] = c.com[1]
        peak_pos[t, 0] = c.peak_pos[0]
        peak_pos[t, 1] = c.peak_pos[1]
        peak_val[t] = c.peak_val
        radius_max[t] = c.radius_max
        radius_gyration[t] = c.radius_gyration
        fwhm_radius[t] = c.fwhm_radius
        dipole[t, 0] = c.dipole[0]
        dipole[t, 1] = c.dipole[1]

    com_unwrapped = unwrap_positions_2d(com_circ, (Ly, Lx), periodic=periodic)
    y0 = com_unwrapped[0, 0] if not np.isnan(com_unwrapped[0, 0]) else 0.0
    x0 = com_unwrapped[0, 1] if not np.isnan(com_unwrapped[0, 1]) else 0.0
    for t in range(T):
        act, _ = extract_activity_and_signed(arr[t], ndim=2, channel=channel)
        if np.isnan(com_unwrapped[t, 0]):
            shape_corr[t] = 0.0
            best_xcorr[t] = 0.0
        else:
            sc, bx = shape_correlation_2d(
                act0, act, (com_unwrapped[t, 0] - y0, com_unwrapped[t, 1] - x0), periodic=periodic
            )
            shape_corr[t] = sc
            best_xcorr[t] = bx

    vel = np.diff(com_unwrapped, axis=0) if T >= 2 else np.zeros((0, 2), dtype=np.float64)
    acc = np.diff(com_unwrapped, n=2, axis=0) if T >= 3 else np.zeros((0, 2), dtype=np.float64)
    net_disp = (
        com_unwrapped[-1] - com_unwrapped[0]
        if (T >= 1 and not np.any(np.isnan(com_unwrapped[-1])) and not np.any(np.isnan(com_unwrapped[0])))
        else np.zeros(2, dtype=np.float64)
    )

    return {
        "com_circ": com_circ,
        "com": com_unwrapped,
        "peak_pos": peak_pos,
        "peak_val": peak_val,
        "radius_max": radius_max,
        "radius_gyration": radius_gyration,
        "fwhm_radius": fwhm_radius,
        "mass_l1": mass_l1,
        "mass_l2": mass_l2,
        "dipole": dipole,
        "n_components": n_components,
        "shape_corr": shape_corr,
        "best_xcorr": best_xcorr,
        "velocity": vel,
        "acceleration": acc,
        "net_displacement": net_disp,
    }


# ---------------------------------------------------------------------------
# Two-Structure Interaction Metrics & Artifact Decomposition (1D & 2D)
# ---------------------------------------------------------------------------


def _pair_motion_decomposition(
    d_com_A: float,
    d_facing_A: float,
    d_outer_A: float,
    d_com_B: float,
    d_facing_B: float,
    d_outer_B: float,
    d_width_A: float,
    d_width_B: float,
    d_mass_A: float,
    d_mass_B: float,
    max_bridge_ratio: float,
    merged: bool,
    *,
    d_peak_A: float | None = None,
    d_peak_B: float | None = None,
    width0_A: float = 0.0,
    width0_B: float = 0.0,
    control_subtracted: bool = False,
    tol: float = 0.05,
) -> dict[str, Any]:
    """Classify apparent two-structure motion into genuine rigid motion vs facing-edge growth / outer-edge fade / mixed deformation.

    Requires BOTH edge coherence (facing & outer edges advancing together without large width distortion)
    AND peak translation consistency (for multi-site CoM shifts) before certifying `"rigid_attraction"` or
    `"rigid_repulsion"`.
    """
    # Positive sign = motion TOWARD partner!
    def _rigid_component(df: float, do: float) -> float:
        if df > 0.0 and do > 0.0:
            return min(df, do)
        if df < 0.0 and do < 0.0:
            return max(df, do)
        return 0.0

    rigid_A = _rigid_component(d_facing_A, d_outer_A)
    rigid_B = _rigid_component(d_facing_B, d_outer_B)
    total_com_inward = d_com_A + d_com_B
    total_rigid_inward = rigid_A + rigid_B
    rigid_fraction = abs(total_rigid_inward) / max(abs(total_com_inward), 1e-12)

    tot_f = d_facing_A + d_facing_B
    tot_o = d_outer_A + d_outer_B
    if tot_f * tot_o > 0.0:
        edge_coherence = min(abs(tot_f), abs(tot_o)) / max(abs(tot_f), abs(tot_o), 1e-12)
    else:
        edge_coherence = 0.0

    rel_width_change = (abs(d_width_A) + abs(d_width_B)) / max(width0_A + width0_B, 1.0)
    total_peak_inward = (float(d_peak_A) + float(d_peak_B)) if (d_peak_A is not None and d_peak_B is not None) else None

    # Peak consistency guard: if CoM shifted by >= 1.5 sites, genuine rigid translation MUST move peaks!
    peak_consistent = True
    if total_peak_inward is not None and abs(total_com_inward) >= 1.5:
        same_sign = (total_peak_inward * total_com_inward) > 0.0
        peak_consistent = same_sign and (abs(total_peak_inward) >= 0.35 * abs(total_com_inward))

    # Rigid-motion gate: high rigid fraction, coherent edges, bounded width distortion, and peak consistency
    is_rigid_motion = (
        rigid_fraction >= 0.65
        and edge_coherence >= 0.65
        and rel_width_change <= 0.20
        and peak_consistent
    )

    facing_growth_score = 0.5 * ((d_facing_A - d_outer_A) + (d_facing_B - d_outer_B))
    outer_fade_score = 0.5 * ((d_outer_A - d_facing_A) + (d_outer_B - d_facing_B))

    if merged:
        cls_label = "merged_or_overlapping"
    elif (
        abs(total_com_inward) < tol
        and abs(d_facing_A) < tol
        and abs(d_facing_B) < tol
        and abs(d_outer_A) < tol
        and abs(d_outer_B) < tol
    ):
        cls_label = "static"
    elif max_bridge_ratio > 0.35:
        cls_label = "merged_or_overlapping"
    elif total_com_inward > tol and is_rigid_motion and total_rigid_inward > 0.5 * tol:
        cls_label = "rigid_attraction"
    elif total_com_inward < -tol and is_rigid_motion and total_rigid_inward < -0.5 * tol:
        cls_label = "rigid_repulsion"
    elif total_com_inward > tol and (facing_growth_score > 0.5 * tol) and (d_width_A + d_width_B > 0.0) and (d_outer_A <= tol and d_outer_B <= tol):
        cls_label = "facing_edge_growth_artifact"
    elif total_com_inward > tol and (outer_fade_score > 0.5 * tol) and (d_mass_A + d_mass_B < 0.0 or d_width_A + d_width_B < 0.0) and (d_facing_A <= tol and d_facing_B <= tol):
        cls_label = "outer_edge_fade_artifact"
    else:
        cls_label = "mixed_deformation"

    return {
        "rigid_motion_A": float(rigid_A),
        "rigid_motion_B": float(rigid_B),
        "total_com_inward": float(total_com_inward),
        "total_rigid_inward": float(total_rigid_inward),
        "rigid_motion_fraction": float(min(1.0, rigid_fraction)) if abs(total_com_inward) >= tol else 0.0,
        "edge_coherence_ratio": float(edge_coherence),
        "rel_width_change": float(rel_width_change),
        "total_peak_inward": total_peak_inward,
        "peak_consistent": bool(peak_consistent),
        "facing_growth_score": float(facing_growth_score),
        "outer_fade_score": float(outer_fade_score),
        "control_subtracted": bool(control_subtracted),
        "motion_classification": cls_label,
    }


def _extract_1d_partition_metrics(
    act: np.ndarray,
    sgn: np.ndarray,
    center_hint: float,
    other_hint: float,
    *,
    threshold: float,
    periodic: bool,
) -> dict[str, float]:
    """Measure one structure inside its Voronoi half-domain closer to `center_hint` than `other_hint`."""
    L = int(act.shape[0])
    xs = np.arange(L, dtype=np.float64)
    d_self = np.abs(np.asarray(wrap_delta(xs - center_hint, float(L), periodic), dtype=np.float64))
    d_other = np.abs(np.asarray(wrap_delta(xs - other_hint, float(L), periodic), dtype=np.float64))
    in_dom = d_self < d_other
    w = np.where(in_dom, act, 0.0)
    mass_l1 = float(np.sum(w))
    mass_l2 = float(np.sqrt(np.sum(w * w)))
    if mass_l1 <= 1e-15:
        return {
            "com": float("nan"),
            "peak_pos": float("nan"),
            "peak_val": 0.0,
            "left_edge": float("nan"),
            "right_edge": float("nan"),
            "left_hm": float("nan"),
            "right_hm": float("nan"),
            "width": 0.0,
            "fwhm": 0.0,
            "mass_l1": 0.0,
            "mass_l2": 0.0,
            "dipole": 0.0,
        }
    sup = np.flatnonzero(in_dom & (act >= threshold))
    if sup.size > 0:
        w_com = np.zeros(L, dtype=np.float64)
        w_com[sup] = act[sup]
        com, _ = circular_mean_1d(w_com, periodic=periodic)
    else:
        com, _ = circular_mean_1d(w, periodic=periodic)
        sup = np.array([int(np.argmax(w))], dtype=np.intp)
    pk_site = int(np.argmax(w))
    pk_val = float(w[pk_site])
    rel_offs = np.asarray(wrap_delta(sup.astype(np.float64) - com, float(L), periodic), dtype=np.float64)
    left_edge = com + float(np.min(rel_offs))
    right_edge = com + float(np.max(rel_offs))
    l_hm, r_hm = _halfmax_edges_1d(w, com, pk_val, periodic, rel_offs, sup)
    dipole = float(np.sum(rel_offs * sgn[sup]) / max(mass_l1, 1e-30))
    return {
        "com": com,
        "peak_pos": float(pk_site),
        "peak_val": pk_val,
        "left_edge": left_edge,
        "right_edge": right_edge,
        "left_hm": l_hm,
        "right_hm": r_hm,
        "width": float(right_edge - left_edge + 1.0),
        "fwhm": float(max(0.0, r_hm - l_hm)),
        "mass_l1": mass_l1,
        "mass_l2": mass_l2,
        "dipole": dipole,
    }


def _midpoint_bridge_1d(
    act: np.ndarray,
    x_a: float,
    x_b: float,
    *,
    periodic: bool,
) -> tuple[float, float]:
    """Return `(min_corridor_activity, exact_midpoint_activity)` along shortest path between `x_a` and `x_b`."""
    L = int(act.shape[0])
    dx = float(wrap_delta(x_b - x_a, float(L), periodic))
    dist = abs(dx)
    if dist < 2.0:
        mid = int(round(x_a + 0.5 * dx)) % L if periodic else int(np.clip(round(x_a + 0.5 * dx), 0, L - 1))
        val = float(act[mid])
        return val, val
    n_steps = max(2, int(round(dist)))
    ts = np.linspace(0.2, 0.8, max(3, int(round(0.6 * n_steps)) + 1))
    vals: list[float] = []
    for alpha in ts:
        pos = x_a + alpha * dx
        idx = int(round(pos)) % L if periodic else int(np.clip(round(pos), 0, L - 1))
        vals.append(float(act[idx]))
    mid_pos = x_a + 0.5 * dx
    mid_idx = int(round(mid_pos)) % L if periodic else int(np.clip(round(mid_pos), 0, L - 1))
    return float(min(vals)), float(act[mid_idx])


def analyze_two_structures_1d(
    traj: np.ndarray,
    *,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
    init_centers: tuple[float, float] | None = None,
    isolated_A_traj: np.ndarray | None = None,
    isolated_B_traj: np.ndarray | None = None,
) -> dict[str, Any]:
    """Analyze a two-structure 1D trajectory with full artifact decomposition & optional isolated-control subtraction.

    Orient A -> B along the shortest initial separation vector `s_AB = sign(wrap_delta(X_B(0) - X_A(0)))`
    so that positive `delta_facing_A` / `delta_outer_A` ALWAYS means moving toward B, and positive
    `delta_facing_B` / `delta_outer_B` ALWAYS means moving toward A.
    """
    arr = np.asarray(traj, dtype=np.float64)
    T = int(arr.shape[0])
    L = int(arr.shape[1])

    # Pre-track isolated controls if provided so A/B labeling is guaranteed consistent
    isoA_tr: dict[str, Any] | None = None
    isoB_tr: dict[str, Any] | None = None
    if isolated_A_traj is not None and isolated_B_traj is not None:
        isoA_tr = track_single_structure_1d(isolated_A_traj, threshold=threshold, periodic=periodic, channel=channel)
        isoB_tr = track_single_structure_1d(isolated_B_traj, threshold=threshold, periodic=periodic, channel=channel)

    # Identify initial two centers
    if init_centers is not None:
        cA_cur, cB_cur = float(init_centers[0]), float(init_centers[1])
    elif isoA_tr is not None and isoB_tr is not None and not np.isnan(isoA_tr["com_circ"][0]) and not np.isnan(isoB_tr["com_circ"][0]):
        cA_cur, cB_cur = float(isoA_tr["com_circ"][0]), float(isoB_tr["com_circ"][0])
    else:
        comps0 = segment_components_1d(arr[0], threshold=threshold, periodic=periodic, channel=channel)
        check_invariant(
            len(comps0) >= 2,
            "PAIR-INIT-COMPS",
            f"Expected >= 2 initial components at t=0 (or provide init_centers), found {len(comps0)}",
        )
        top2 = sorted(comps0[:2], key=lambda c: c.com)
        cA_cur, cB_cur = top2[0].com, top2[1].com

    # Canonical orientation: dir_AB = +1 if B is to the right of A along shortest path, else -1
    init_sep_signed = float(wrap_delta(cB_cur - cA_cur, float(L), periodic))
    if periodic and abs(abs(init_sep_signed) - 0.5 * float(L)) < 1e-9:
        init_sep_signed = 0.5 * float(L) if cB_cur >= cA_cur else -0.5 * float(L)
    dir_AB = 1.0 if init_sep_signed >= 0.0 else -1.0

    X_A_circ = np.full(T, np.nan, dtype=np.float64)
    X_B_circ = np.full(T, np.nan, dtype=np.float64)
    P_A_circ = np.full(T, np.nan, dtype=np.float64)
    P_B_circ = np.full(T, np.nan, dtype=np.float64)
    # Edges stored as relative offsets from CoM (to attach to unwrapped CoM cleanly)
    fA_rel = np.full(T, np.nan, dtype=np.float64)
    oA_rel = np.full(T, np.nan, dtype=np.float64)
    fB_rel = np.full(T, np.nan, dtype=np.float64)
    oB_rel = np.full(T, np.nan, dtype=np.float64)
    fA_hm_rel = np.full(T, np.nan, dtype=np.float64)
    oA_hm_rel = np.full(T, np.nan, dtype=np.float64)
    fB_hm_rel = np.full(T, np.nan, dtype=np.float64)
    oB_hm_rel = np.full(T, np.nan, dtype=np.float64)
    wA = np.zeros(T, dtype=np.float64)
    wB = np.zeros(T, dtype=np.float64)
    mA = np.zeros(T, dtype=np.float64)
    mB = np.zeros(T, dtype=np.float64)
    pkA = np.zeros(T, dtype=np.float64)
    pkB = np.zeros(T, dtype=np.float64)
    bridge_min = np.zeros(T, dtype=np.float64)
    bridge_mid = np.zeros(T, dtype=np.float64)
    bridge_ratio = np.zeros(T, dtype=np.float64)
    n_comps = np.zeros(T, dtype=np.int32)

    for t in range(T):
        act, sgn = extract_activity_and_signed(arr[t], ndim=1, channel=channel)
        comps = segment_components_1d(arr[t], threshold=threshold, periodic=periodic, channel=channel)
        n_comps[t] = len(comps)

        m_a = _extract_1d_partition_metrics(act, sgn, cA_cur, cB_cur, threshold=threshold, periodic=periodic)
        m_b = _extract_1d_partition_metrics(act, sgn, cB_cur, cA_cur, threshold=threshold, periodic=periodic)

        if not np.isnan(m_a["com"]):
            cA_cur = m_a["com"]
        if not np.isnan(m_b["com"]):
            cB_cur = m_b["com"]

        X_A_circ[t] = m_a["com"]
        X_B_circ[t] = m_b["com"]
        P_A_circ[t] = m_a["peak_pos"]
        P_B_circ[t] = m_b["peak_pos"]
        wA[t] = m_a["width"]
        wB[t] = m_b["width"]
        mA[t] = m_a["mass_l1"]
        mB[t] = m_b["mass_l1"]
        pkA[t] = m_a["peak_val"]
        pkB[t] = m_b["peak_val"]

        if dir_AB > 0:
            # A is on left, B is on right: A's facing edge is right_edge, outer is left_edge
            fA_rel[t] = m_a["right_edge"] - m_a["com"]
            oA_rel[t] = m_a["left_edge"] - m_a["com"]
            fA_hm_rel[t] = m_a["right_hm"] - m_a["com"]
            oA_hm_rel[t] = m_a["left_hm"] - m_a["com"]
            # B's facing edge is left_edge, outer is right_edge
            fB_rel[t] = m_b["left_edge"] - m_b["com"]
            oB_rel[t] = m_b["right_edge"] - m_b["com"]
            fB_hm_rel[t] = m_b["left_hm"] - m_b["com"]
            oB_hm_rel[t] = m_b["right_hm"] - m_b["com"]
        else:
            fA_rel[t] = m_a["left_edge"] - m_a["com"]
            oA_rel[t] = m_a["right_edge"] - m_a["com"]
            fA_hm_rel[t] = m_a["left_hm"] - m_a["com"]
            oA_hm_rel[t] = m_a["right_hm"] - m_a["com"]
            fB_rel[t] = m_b["right_edge"] - m_b["com"]
            oB_rel[t] = m_b["left_edge"] - m_b["com"]
            fB_hm_rel[t] = m_b["right_hm"] - m_b["com"]
            oB_hm_rel[t] = m_b["left_hm"] - m_b["com"]

        if not np.isnan(m_a["com"]) and not np.isnan(m_b["com"]):
            b_min, b_mid = _midpoint_bridge_1d(act, m_a["com"], m_b["com"], periodic=periodic)
            bridge_min[t] = b_min
            bridge_mid[t] = b_mid
            denom = min(pkA[t], pkB[t])
            bridge_ratio[t] = b_min / denom if denom > 1e-12 else 0.0

    X_A = unwrap_positions_1d(X_A_circ, float(L), periodic=periodic)
    X_B = unwrap_positions_1d(X_B_circ, float(L), periodic=periodic)
    P_A = unwrap_positions_1d(P_A_circ, float(L), periodic=periodic)
    P_B = unwrap_positions_1d(P_B_circ, float(L), periodic=periodic)
    # Shift X_B by an integer multiple of L so that X_B[0] - X_A[0] == init_sep_signed
    if periodic and T > 0 and not np.isnan(X_A[0]) and not np.isnan(X_B[0]):
        k_wrap = round((X_A[0] + init_sep_signed - X_B[0]) / float(L))
        X_B = X_B + k_wrap * float(L)

    R = dir_AB * (X_B - X_A)
    dR = np.diff(R) if T >= 2 else np.zeros(0, dtype=np.float64)
    d2R = np.diff(R, n=2) if T >= 3 else np.zeros(0, dtype=np.float64)

    facing_A = X_A + fA_rel
    outer_A = X_A + oA_rel
    facing_B = X_B + fB_rel
    outer_B = X_B + oB_rel
    facing_hm_A = X_A + fA_hm_rel
    outer_hm_A = X_A + oA_hm_rel
    facing_hm_B = X_B + fB_hm_rel
    outer_hm_B = X_B + oB_hm_rel

    # Inward displacements (positive = toward partner) using half-max edges & peaks
    inward_com_A = dir_AB * (X_A - X_A[0])
    inward_com_B = -dir_AB * (X_B - X_B[0])
    inward_peak_A = dir_AB * (P_A - P_A[0])
    inward_peak_B = -dir_AB * (P_B - P_B[0])
    inward_facing_A = dir_AB * (facing_hm_A - facing_hm_A[0])
    inward_outer_A = dir_AB * (outer_hm_A - outer_hm_A[0])
    inward_facing_B = -dir_AB * (facing_hm_B - facing_hm_B[0])
    inward_outer_B = -dir_AB * (outer_hm_B - outer_hm_B[0])

    # Evaluate raw artifact decomposition at the final valid time step
    valid_t = np.flatnonzero(~np.isnan(X_A) & ~np.isnan(X_B))
    t_end = int(valid_t[-1]) if valid_t.size > 0 else 0
    merged_flag = bool(n_comps[t_end] < 2 and mA[t_end] + mB[t_end] > 0.0)
    max_br = float(np.max(bridge_ratio[: t_end + 1])) if t_end >= 0 else 0.0

    raw_decomp = _pair_motion_decomposition(
        d_com_A=float(inward_com_A[t_end]) if not np.isnan(inward_com_A[t_end]) else 0.0,
        d_facing_A=float(inward_facing_A[t_end]) if not np.isnan(inward_facing_A[t_end]) else 0.0,
        d_outer_A=float(inward_outer_A[t_end]) if not np.isnan(inward_outer_A[t_end]) else 0.0,
        d_com_B=float(inward_com_B[t_end]) if not np.isnan(inward_com_B[t_end]) else 0.0,
        d_facing_B=float(inward_facing_B[t_end]) if not np.isnan(inward_facing_B[t_end]) else 0.0,
        d_outer_B=float(inward_outer_B[t_end]) if not np.isnan(inward_outer_B[t_end]) else 0.0,
        d_width_A=float(wA[t_end] - wA[0]),
        d_width_B=float(wB[t_end] - wB[0]),
        d_mass_A=float(mA[t_end] - mA[0]),
        d_mass_B=float(mB[t_end] - mB[0]),
        max_bridge_ratio=max_br,
        merged=merged_flag,
        d_peak_A=float(inward_peak_A[t_end]) if not np.isnan(inward_peak_A[t_end]) else 0.0,
        d_peak_B=float(inward_peak_B[t_end]) if not np.isnan(inward_peak_B[t_end]) else 0.0,
        width0_A=float(wA[0]),
        width0_B=float(wB[0]),
        control_subtracted=False,
    )

    # Matched isolated-control subtraction (also updates primary `artifact_decomposition`!)
    isolated_report: dict[str, Any] | None = None
    decomp = raw_decomp
    if isoA_tr is not None and isoB_tr is not None:
        xA_iso = isoA_tr["com"].copy()
        xB_iso = isoB_tr["com"].copy()
        pA_iso = unwrap_positions_1d(isoA_tr["peak_pos"], float(L), periodic=periodic)
        pB_iso = unwrap_positions_1d(isoB_tr["peak_pos"], float(L), periodic=periodic)
        if periodic and T > 0 and not np.isnan(xA_iso[0]) and not np.isnan(xB_iso[0]):
            sep0_iso = float(wrap_delta(xB_iso[0] - xA_iso[0], float(L), periodic))
            if abs(abs(sep0_iso) - 0.5 * float(L)) < 1e-9:
                sep0_iso = 0.5 * float(L) if xB_iso[0] >= xA_iso[0] else -0.5 * float(L)
            k_iso = round((xA_iso[0] + sep0_iso - xB_iso[0]) / float(L))
            xB_iso = xB_iso + k_iso * float(L)
        R_iso = dir_AB * (xB_iso - xA_iso)
        net_delta_R = (R - R[0]) - (R_iso - R_iso[0])
        net_dR = dR - (np.diff(R_iso) if T >= 2 else np.zeros(0, dtype=np.float64))
        net_d2R = d2R - (np.diff(R_iso, n=2) if T >= 3 else np.zeros(0, dtype=np.float64))
        net_inward_A = inward_com_A - dir_AB * (xA_iso - xA_iso[0])
        net_inward_B = inward_com_B - (-dir_AB * (xB_iso - xB_iso[0]))
        net_peak_A = inward_peak_A - dir_AB * (pA_iso - pA_iso[0])
        net_peak_B = inward_peak_B - (-dir_AB * (pB_iso - pB_iso[0]))

        if dir_AB > 0:
            iso_fA = isoA_tr["right_halfmax_edge"]
            iso_oA = isoA_tr["left_halfmax_edge"]
            iso_fB = isoB_tr["left_halfmax_edge"]
            iso_oB = isoB_tr["right_halfmax_edge"]
        else:
            iso_fA = isoA_tr["left_halfmax_edge"]
            iso_oA = isoA_tr["right_halfmax_edge"]
            iso_fB = isoB_tr["right_halfmax_edge"]
            iso_oB = isoB_tr["left_halfmax_edge"]
        net_facing_A = inward_facing_A - dir_AB * (iso_fA - iso_fA[0])
        net_outer_A = inward_outer_A - dir_AB * (iso_oA - iso_oA[0])
        net_facing_B = inward_facing_B - (-dir_AB * (iso_fB - iso_fB[0]))
        net_outer_B = inward_outer_B - (-dir_AB * (iso_oB - iso_oB[0]))
        net_dwA = (wA[t_end] - wA[0]) - (isoA_tr["width_support"][t_end] - isoA_tr["width_support"][0])
        net_dwB = (wB[t_end] - wB[0]) - (isoB_tr["width_support"][t_end] - isoB_tr["width_support"][0])
        net_dmA = (mA[t_end] - mA[0]) - (isoA_tr["mass_l1"][t_end] - isoA_tr["mass_l1"][0])
        net_dmB = (mB[t_end] - mB[0]) - (isoB_tr["mass_l1"][t_end] - isoB_tr["mass_l1"][0])

        decomp = _pair_motion_decomposition(
            d_com_A=float(net_inward_A[t_end]) if not np.isnan(net_inward_A[t_end]) else 0.0,
            d_facing_A=float(net_facing_A[t_end]) if not np.isnan(net_facing_A[t_end]) else 0.0,
            d_outer_A=float(net_outer_A[t_end]) if not np.isnan(net_outer_A[t_end]) else 0.0,
            d_com_B=float(net_inward_B[t_end]) if not np.isnan(net_inward_B[t_end]) else 0.0,
            d_facing_B=float(net_facing_B[t_end]) if not np.isnan(net_facing_B[t_end]) else 0.0,
            d_outer_B=float(net_outer_B[t_end]) if not np.isnan(net_outer_B[t_end]) else 0.0,
            d_width_A=float(net_dwA),
            d_width_B=float(net_dwB),
            d_mass_A=float(net_dmA),
            d_mass_B=float(net_dmB),
            max_bridge_ratio=max_br,
            merged=merged_flag,
            d_peak_A=float(net_peak_A[t_end]) if not np.isnan(net_peak_A[t_end]) else 0.0,
            d_peak_B=float(net_peak_B[t_end]) if not np.isnan(net_peak_B[t_end]) else 0.0,
            width0_A=float(wA[0]),
            width0_B=float(wB[0]),
            control_subtracted=True,
        )

        superpos_res = arr - (np.asarray(isolated_A_traj, dtype=np.float64) + np.asarray(isolated_B_traj, dtype=np.float64))
        res_l2 = np.sqrt(np.sum(superpos_res.reshape(T, -1) ** 2, axis=1))
        isolated_report = {
            "R_isolated": R_iso,
            "net_delta_R": net_delta_R,
            "net_dR": net_dR,
            "net_d2R": net_d2R,
            "net_inward_A": net_inward_A,
            "net_inward_B": net_inward_B,
            "nonlinear_residual_l2": res_l2,
        }

    return {
        "X_A": X_A,
        "X_B": X_B,
        "P_A": P_A,
        "P_B": P_B,
        "R": R,
        "dR": dR,
        "d2R": d2R,
        "facing_edge_A": facing_A,
        "outer_edge_A": outer_A,
        "facing_edge_B": facing_B,
        "outer_edge_B": outer_B,
        "facing_halfmax_A": facing_hm_A,
        "outer_halfmax_A": outer_hm_A,
        "facing_halfmax_B": facing_hm_B,
        "outer_halfmax_B": outer_hm_B,
        "inward_com_A": inward_com_A,
        "inward_com_B": inward_com_B,
        "inward_peak_A": inward_peak_A,
        "inward_peak_B": inward_peak_B,
        "inward_facing_A": inward_facing_A,
        "inward_outer_A": inward_outer_A,
        "inward_facing_B": inward_facing_B,
        "inward_outer_B": inward_outer_B,
        "width_A": wA,
        "width_B": wB,
        "mass_A": mA,
        "mass_B": mB,
        "bridge_min_activity": bridge_min,
        "bridge_mid_activity": bridge_mid,
        "bridge_ratio": bridge_ratio,
        "n_components": n_comps,
        "artifact_decomposition": decomp,
        "raw_artifact_decomposition": raw_decomp,
        "isolated_control": isolated_report,
    }


def analyze_two_structures_2d(
    traj: np.ndarray,
    *,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
    init_centers: tuple[tuple[float, float], tuple[float, float]] | None = None,
    isolated_A_traj: np.ndarray | None = None,
    isolated_B_traj: np.ndarray | None = None,
) -> dict[str, Any]:
    """Analyze a two-structure 2D trajectory `(T, Ly, Lx)` or `(T, Ly, Lx, S)` with projected edge & bridge metrics."""
    arr = np.asarray(traj, dtype=np.float64)
    T = int(arr.shape[0])
    Ly, Lx = int(arr.shape[1]), int(arr.shape[2])

    isoA_tr: dict[str, Any] | None = None
    isoB_tr: dict[str, Any] | None = None
    if isolated_A_traj is not None and isolated_B_traj is not None:
        isoA_tr = track_single_structure_2d(isolated_A_traj, threshold=threshold, periodic=periodic, channel=channel)
        isoB_tr = track_single_structure_2d(isolated_B_traj, threshold=threshold, periodic=periodic, channel=channel)

    if init_centers is not None:
        cA_cur = (float(init_centers[0][0]), float(init_centers[0][1]))
        cB_cur = (float(init_centers[1][0]), float(init_centers[1][1]))
    elif isoA_tr is not None and isoB_tr is not None and not np.any(np.isnan(isoA_tr["com_circ"][0])) and not np.any(np.isnan(isoB_tr["com_circ"][0])):
        cA_cur = (float(isoA_tr["com_circ"][0, 0]), float(isoA_tr["com_circ"][0, 1]))
        cB_cur = (float(isoB_tr["com_circ"][0, 0]), float(isoB_tr["com_circ"][0, 1]))
    else:
        comps0 = segment_components_2d(arr[0], threshold=threshold, periodic=periodic, channel=channel)
        check_invariant(
            len(comps0) >= 2,
            "PAIR2D-INIT-COMPS",
            f"Expected >= 2 initial 2D components at t=0 (or provide init_centers), found {len(comps0)}",
        )
        top2 = sorted(comps0[:2], key=lambda c: c.com)
        cA_cur, cB_cur = top2[0].com, top2[1].com

    dy0 = float(wrap_delta(cB_cur[0] - cA_cur[0], float(Ly), periodic))
    dx0 = float(wrap_delta(cB_cur[1] - cA_cur[1], float(Lx), periodic))
    r0 = float(np.hypot(dy0, dx0))
    u_vec = np.array([dy0 / max(r0, 1e-12), dx0 / max(r0, 1e-12)], dtype=np.float64)

    yy, xx = np.meshgrid(np.arange(Ly, dtype=np.float64), np.arange(Lx, dtype=np.float64), indexing="ij")

    X_A_circ = np.full((T, 2), np.nan, dtype=np.float64)
    X_B_circ = np.full((T, 2), np.nan, dtype=np.float64)
    P_A_circ = np.full((T, 2), np.nan, dtype=np.float64)
    P_B_circ = np.full((T, 2), np.nan, dtype=np.float64)
    fA_proj = np.full(T, np.nan, dtype=np.float64)
    oA_proj = np.full(T, np.nan, dtype=np.float64)
    fB_proj = np.full(T, np.nan, dtype=np.float64)
    oB_proj = np.full(T, np.nan, dtype=np.float64)
    wA = np.zeros(T, dtype=np.float64)
    wB = np.zeros(T, dtype=np.float64)
    mA = np.zeros(T, dtype=np.float64)
    mB = np.zeros(T, dtype=np.float64)
    bridge_min = np.zeros(T, dtype=np.float64)
    bridge_ratio = np.zeros(T, dtype=np.float64)
    n_comps = np.zeros(T, dtype=np.int32)

    for t in range(T):
        act, _ = extract_activity_and_signed(arr[t], ndim=2, channel=channel)
        comps = segment_components_2d(arr[t], threshold=threshold, periodic=periodic, channel=channel)
        n_comps[t] = len(comps)

        dA = np.hypot(
            wrap_delta(yy - cA_cur[0], float(Ly), periodic),
            wrap_delta(xx - cA_cur[1], float(Lx), periodic),
        )
        dB = np.hypot(
            wrap_delta(yy - cB_cur[0], float(Ly), periodic),
            wrap_delta(xx - cB_cur[1], float(Lx), periodic),
        )
        domA = dA < dB
        domB = ~domA

        def _dom_stats(dom: np.ndarray, sign_toward_partner: float) -> tuple[tuple[float, float], tuple[float, float], float, float, float, float, float]:
            w = np.where(dom, act, 0.0)
            mass = float(np.sum(w))
            if mass <= 1e-15:
                return (float("nan"), float("nan")), (float("nan"), float("nan")), 0.0, 0.0, float("nan"), float("nan"), 0.0
            sup_mask = dom & (act >= threshold)
            w_com = np.where(sup_mask, act, 0.0) if bool(np.any(sup_mask)) else w
            wy = np.sum(w_com, axis=1)
            wx = np.sum(w_com, axis=0)
            yc, _ = circular_mean_1d(wy, periodic=periodic)
            xc, _ = circular_mean_1d(wx, periodic=periodic)
            pk_flat = int(np.argmax(w))
            pk_y, pk_x = divmod(pk_flat, Lx)
            pk = float(w[pk_y, pk_x])
            pts = np.argwhere(dom & (act >= 0.1 * max(threshold, pk)))
            if pts.size == 0:
                return (yc, xc), (float(pk_y), float(pk_x)), mass, pk, 0.0, 0.0, 0.0
            ry = np.asarray(wrap_delta(pts[:, 0].astype(np.float64) - yc, float(Ly), periodic), dtype=np.float64)
            rx = np.asarray(wrap_delta(pts[:, 1].astype(np.float64) - xc, float(Lx), periodic), dtype=np.float64)
            proj = sign_toward_partner * (ry * u_vec[0] + rx * u_vec[1])
            pvals = act[pts[:, 0], pts[:, 1]]
            # Continuous sub-pixel half-max edges on the 1D axial max-projection (eliminates integer pixel stairstepping)
            k_bins = np.rint(proj).astype(np.int32)
            k_min = int(np.min(k_bins)) - 1
            k_max = int(np.max(k_bins)) + 1
            n_bins = k_max - k_min + 1
            axial_prof = np.zeros(n_bins, dtype=np.float64)
            for kb, pv in zip(k_bins, pvals):
                bi = int(kb) - k_min
                if pv > axial_prof[bi]:
                    axial_prof[bi] = float(pv)
            half = 0.5 * pk
            hm_bins = np.flatnonzero(axial_prof >= half)
            if hm_bins.size == 0:
                return (yc, xc), (float(pk_y), float(pk_x)), mass, pk, 0.0, 0.0, 0.0
            bi_o = int(hm_bins[0])
            bi_f = int(hm_bins[-1])
            o_ext = float(bi_o + k_min)
            f_ext = float(bi_f + k_min)
            if bi_o > 0 and axial_prof[bi_o] >= half > axial_prof[bi_o - 1] and (axial_prof[bi_o] - axial_prof[bi_o - 1]) > 1e-15:
                o_ext -= (axial_prof[bi_o] - half) / (axial_prof[bi_o] - axial_prof[bi_o - 1])
            if bi_f + 1 < n_bins and axial_prof[bi_f] >= half > axial_prof[bi_f + 1] and (axial_prof[bi_f] - axial_prof[bi_f + 1]) > 1e-15:
                f_ext += (axial_prof[bi_f] - half) / (axial_prof[bi_f] - axial_prof[bi_f + 1])
            return (yc, xc), (float(pk_y), float(pk_x)), mass, pk, f_ext, o_ext, float(max(0.0, f_ext - o_ext))

        comA, peakA, massA, pkA, fA_e, oA_e, widA = _dom_stats(domA, +1.0)
        comB, peakB, massB, pkB, fB_e, oB_e, widB = _dom_stats(domB, -1.0)

        if not np.isnan(comA[0]):
            cA_cur = comA
        if not np.isnan(comB[0]):
            cB_cur = comB

        X_A_circ[t] = comA
        X_B_circ[t] = comB
        P_A_circ[t] = peakA
        P_B_circ[t] = peakB
        mA[t], mB[t] = massA, massB
        wA[t], wB[t] = widA, widB
        fA_proj[t], oA_proj[t] = fA_e, oA_e
        fB_proj[t], oB_proj[t] = fB_e, oB_e

        # Sample line segment between comA and comB for bridge activity
        if not np.isnan(comA[0]) and not np.isnan(comB[0]):
            sdy = float(wrap_delta(comB[0] - comA[0], float(Ly), periodic))
            sdx = float(wrap_delta(comB[1] - comA[1], float(Lx), periodic))
            n_s = max(3, int(round(0.6 * np.hypot(sdy, sdx))) + 1)
            line_vals: list[float] = []
            for alpha in np.linspace(0.2, 0.8, n_s):
                py = comA[0] + alpha * sdy
                px = comA[1] + alpha * sdx
                iy = int(round(py)) % Ly if periodic else int(np.clip(round(py), 0, Ly - 1))
                ix = int(round(px)) % Lx if periodic else int(np.clip(round(px), 0, Lx - 1))
                line_vals.append(float(act[iy, ix]))
            bridge_min[t] = float(min(line_vals))
            denom = min(pkA, pkB)
            bridge_ratio[t] = bridge_min[t] / denom if denom > 1e-12 else 0.0

    X_A = unwrap_positions_2d(X_A_circ, (Ly, Lx), periodic=periodic)
    X_B = unwrap_positions_2d(X_B_circ, (Ly, Lx), periodic=periodic)
    P_A = unwrap_positions_2d(P_A_circ, (Ly, Lx), periodic=periodic)
    P_B = unwrap_positions_2d(P_B_circ, (Ly, Lx), periodic=periodic)
    if periodic and T > 0 and not np.any(np.isnan(X_A[0])) and not np.any(np.isnan(X_B[0])):
        ky = round((X_A[0, 0] + dy0 - X_B[0, 0]) / float(Ly))
        kx = round((X_A[0, 1] + dx0 - X_B[0, 1]) / float(Lx))
        X_B[:, 0] += ky * float(Ly)
        X_B[:, 1] += kx * float(Lx)

    sep_vec = X_B - X_A
    R = np.linalg.norm(sep_vec, axis=1)
    dR = np.diff(R) if T >= 2 else np.zeros(0, dtype=np.float64)
    d2R = np.diff(R, n=2) if T >= 3 else np.zeros(0, dtype=np.float64)

    inward_com_A = (X_A - X_A[0]) @ u_vec
    inward_com_B = -((X_B - X_B[0]) @ u_vec)
    inward_peak_A = (P_A - P_A[0]) @ u_vec
    inward_peak_B = -((P_B - P_B[0]) @ u_vec)
    inward_facing_A = inward_com_A + (fA_proj - fA_proj[0])
    inward_outer_A = inward_com_A + (oA_proj - oA_proj[0])
    inward_facing_B = inward_com_B + (fB_proj - fB_proj[0])
    inward_outer_B = inward_com_B + (oB_proj - oB_proj[0])

    valid_t = np.flatnonzero(~np.isnan(X_A[:, 0]) & ~np.isnan(X_B[:, 0]))
    t_end = int(valid_t[-1]) if valid_t.size > 0 else 0
    merged_flag = bool(n_comps[t_end] < 2 and mA[t_end] + mB[t_end] > 0.0)
    max_br = float(np.max(bridge_ratio[: t_end + 1])) if t_end >= 0 else 0.0

    raw_decomp = _pair_motion_decomposition(
        d_com_A=float(inward_com_A[t_end]) if not np.isnan(inward_com_A[t_end]) else 0.0,
        d_facing_A=float(inward_facing_A[t_end]) if not np.isnan(inward_facing_A[t_end]) else 0.0,
        d_outer_A=float(inward_outer_A[t_end]) if not np.isnan(inward_outer_A[t_end]) else 0.0,
        d_com_B=float(inward_com_B[t_end]) if not np.isnan(inward_com_B[t_end]) else 0.0,
        d_facing_B=float(inward_facing_B[t_end]) if not np.isnan(inward_facing_B[t_end]) else 0.0,
        d_outer_B=float(inward_outer_B[t_end]) if not np.isnan(inward_outer_B[t_end]) else 0.0,
        d_width_A=float(wA[t_end] - wA[0]),
        d_width_B=float(wB[t_end] - wB[0]),
        d_mass_A=float(mA[t_end] - mA[0]),
        d_mass_B=float(mB[t_end] - mB[0]),
        max_bridge_ratio=max_br,
        merged=merged_flag,
        d_peak_A=float(inward_peak_A[t_end]) if not np.isnan(inward_peak_A[t_end]) else 0.0,
        d_peak_B=float(inward_peak_B[t_end]) if not np.isnan(inward_peak_B[t_end]) else 0.0,
        width0_A=float(wA[0]),
        width0_B=float(wB[0]),
        control_subtracted=False,
    )

    isolated_report: dict[str, Any] | None = None
    decomp = raw_decomp
    if isoA_tr is not None and isoB_tr is not None:
        xA_i = isoA_tr["com"].copy()
        xB_i = isoB_tr["com"].copy()
        pA_i = unwrap_positions_2d(isoA_tr["peak_pos"], (Ly, Lx), periodic=periodic)
        pB_i = unwrap_positions_2d(isoB_tr["peak_pos"], (Ly, Lx), periodic=periodic)
        if periodic and T > 0 and not np.any(np.isnan(xA_i[0])) and not np.any(np.isnan(xB_i[0])):
            dy_i = float(wrap_delta(xB_i[0, 0] - xA_i[0, 0], float(Ly), periodic))
            dx_i = float(wrap_delta(xB_i[0, 1] - xA_i[0, 1], float(Lx), periodic))
            xB_i[:, 0] += round((xA_i[0, 0] + dy_i - xB_i[0, 0]) / float(Ly)) * float(Ly)
            xB_i[:, 1] += round((xA_i[0, 1] + dx_i - xB_i[0, 1]) / float(Lx)) * float(Lx)
        R_iso = np.linalg.norm(xB_i - xA_i, axis=1)
        iso_in_A = (xA_i - xA_i[0]) @ u_vec
        iso_in_B = -((xB_i - xB_i[0]) @ u_vec)
        iso_pk_A = (pA_i - pA_i[0]) @ u_vec
        iso_pk_B = -((pB_i - pB_i[0]) @ u_vec)
        net_in_A = inward_com_A - iso_in_A
        net_in_B = inward_com_B - iso_in_B
        net_fA = inward_facing_A - iso_in_A
        net_oA = inward_outer_A - iso_in_A
        net_fB = inward_facing_B - iso_in_B
        net_oB = inward_outer_B - iso_in_B
        net_pA = inward_peak_A - iso_pk_A
        net_pB = inward_peak_B - iso_pk_B
        decomp = _pair_motion_decomposition(
            d_com_A=float(net_in_A[t_end]) if not np.isnan(net_in_A[t_end]) else 0.0,
            d_facing_A=float(net_fA[t_end]) if not np.isnan(net_fA[t_end]) else 0.0,
            d_outer_A=float(net_oA[t_end]) if not np.isnan(net_oA[t_end]) else 0.0,
            d_com_B=float(net_in_B[t_end]) if not np.isnan(net_in_B[t_end]) else 0.0,
            d_facing_B=float(net_fB[t_end]) if not np.isnan(net_fB[t_end]) else 0.0,
            d_outer_B=float(net_oB[t_end]) if not np.isnan(net_oB[t_end]) else 0.0,
            d_width_A=float(wA[t_end] - wA[0]),
            d_width_B=float(wB[t_end] - wB[0]),
            d_mass_A=float((mA[t_end] - mA[0]) - (isoA_tr["mass_l1"][t_end] - isoA_tr["mass_l1"][0])),
            d_mass_B=float((mB[t_end] - mB[0]) - (isoB_tr["mass_l1"][t_end] - isoB_tr["mass_l1"][0])),
            max_bridge_ratio=max_br,
            merged=merged_flag,
            d_peak_A=float(net_pA[t_end]) if not np.isnan(net_pA[t_end]) else 0.0,
            d_peak_B=float(net_pB[t_end]) if not np.isnan(net_pB[t_end]) else 0.0,
            width0_A=float(wA[0]),
            width0_B=float(wB[0]),
            control_subtracted=True,
        )
        isolated_report = {
            "R_isolated": R_iso,
            "net_delta_R": (R - R[0]) - (R_iso - R_iso[0]),
            "net_dR": dR - (np.diff(R_iso) if T >= 2 else np.zeros(0, dtype=np.float64)),
            "net_d2R": d2R - (np.diff(R_iso, n=2) if T >= 3 else np.zeros(0, dtype=np.float64)),
            "net_inward_A": net_in_A,
            "net_inward_B": net_in_B,
        }

    return {
        "X_A": X_A,
        "X_B": X_B,
        "P_A": P_A,
        "P_B": P_B,
        "R": R,
        "dR": dR,
        "d2R": d2R,
        "inward_com_A": inward_com_A,
        "inward_com_B": inward_com_B,
        "inward_peak_A": inward_peak_A,
        "inward_peak_B": inward_peak_B,
        "inward_facing_A": inward_facing_A,
        "inward_outer_A": inward_outer_A,
        "inward_facing_B": inward_facing_B,
        "inward_outer_B": inward_outer_B,
        "width_A": wA,
        "width_B": wB,
        "mass_A": mA,
        "mass_B": mB,
        "bridge_min_activity": bridge_min,
        "bridge_ratio": bridge_ratio,
        "n_components": n_comps,
        "artifact_decomposition": decomp,
        "raw_artifact_decomposition": raw_decomp,
        "isolated_control": isolated_report,
    }


# ---------------------------------------------------------------------------
# Trajectory Morphology Classifier
# ---------------------------------------------------------------------------


def classify_morphology(
    traj: np.ndarray,
    *,
    ndim: int = 1,
    threshold: float = 1e-3,
    periodic: bool = True,
    channel: int | str = "norm",
    extinction_tol: float = 1e-5,
) -> dict[str, Any]:
    """Classify a 1D or 2D trajectory into one of `MORPHOLOGY_CLASSES` with diagnostic metrics."""
    arr = np.asarray(traj, dtype=np.float64)
    T = int(arr.shape[0])
    check_invariant(T >= 2, "CLASSIFY-T", f"Trajectory needs T >= 2 frames, got {T}")

    act_end, _ = extract_activity_and_signed(arr[-1], ndim=ndim, channel=channel)
    max_end = float(np.max(act_end))
    if max_end <= extinction_tol:
        return {"morphology": "extinction", "max_end": max_end}

    spatial_size = int(np.prod(arr.shape[1 : 1 + ndim]))
    active_frac_0 = float(np.mean(extract_activity_and_signed(arr[0], ndim=ndim, channel=channel)[0] >= threshold))
    active_frac_end = float(np.mean(act_end >= threshold))

    if ndim == 1:
        tr = track_single_structure_1d(arr, threshold=threshold, periodic=periodic, channel=channel)
        n0 = int(tr["n_components"][0])
        n_end = int(tr["n_components"][-1])
        disp = abs(float(tr["net_displacement"]))
    else:
        tr = track_single_structure_2d(arr, threshold=threshold, periodic=periodic, channel=channel)
        n0 = int(tr["n_components"][0])
        n_end = int(tr["n_components"][-1])
        disp = float(np.linalg.norm(tr["net_displacement"]))

    # Check domain-filling expansion
    if active_frac_end >= 0.75 and active_frac_end > active_frac_0 + 0.25:
        return {
            "morphology": "expansion",
            "active_frac_0": active_frac_0,
            "active_frac_end": active_frac_end,
            "net_displacement": disp,
        }

    # Check merger vs fragmentation
    if n0 >= 2 and n_end == 1:
        return {"morphology": "merger", "n_comp_0": n0, "n_comp_end": n_end, "net_displacement": disp}
    if n0 == 1 and n_end >= 2 and active_frac_end < 0.75:
        return {"morphology": "fragmentation", "n_comp_0": n0, "n_comp_end": n_end, "net_displacement": disp}

    # Tail stationarity / periodicity check (last 25% of frames)
    tail_start = max(1, (3 * T) // 4)
    tail_diffs = np.max(np.abs(np.diff(arr[tail_start:], axis=0)).reshape(T - 1 - tail_start, -1), axis=1)
    max_tail_diff = float(np.max(tail_diffs)) if tail_diffs.size > 0 else 0.0

    # Check translation vs static_pinning vs oscillation vs irregular
    if disp >= 1.5 and float(tr["best_xcorr"][-1]) >= 0.5 and active_frac_end < 0.6:
        return {
            "morphology": "translation",
            "net_displacement": disp,
            "best_xcorr_end": float(tr["best_xcorr"][-1]),
            "active_frac_end": active_frac_end,
        }

    if max_tail_diff <= 1e-6 and disp < 1.0:
        return {
            "morphology": "static_pinning",
            "net_displacement": disp,
            "max_tail_diff": max_tail_diff,
            "active_frac_end": active_frac_end,
        }

    # Check oscillation (period 2..min(32, T//4))
    max_p = min(32, max(2, (T - tail_start) // 2))
    best_period = 0
    for p in range(2, max_p + 1):
        if T - 1 - p < tail_start:
            break
        err = float(np.max(np.abs(arr[-1] - arr[-1 - p])))
        if err <= 1e-4:
            best_period = p
            break
    if best_period > 0 and disp < 1.5:
        return {
            "morphology": "oscillation",
            "period": best_period,
            "net_displacement": disp,
            "active_frac_end": active_frac_end,
        }

    # Check moderate expansion (support doubled)
    if active_frac_end > max(0.35, 2.0 * active_frac_0) and spatial_size >= 8:
        return {
            "morphology": "expansion",
            "active_frac_0": active_frac_0,
            "active_frac_end": active_frac_end,
            "net_displacement": disp,
        }

    return {
        "morphology": "irregular",
        "net_displacement": disp,
        "max_tail_diff": max_tail_diff,
        "active_frac_end": active_frac_end,
    }
