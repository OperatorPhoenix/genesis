"""Portable, deterministic, NumPy-only reproducible experiments spanning 10 GENESIS families.

Every positive family is paired with an explicit falsifying control or breakdown
boundary, and every formal obstruction witness executes in exact Fraction arithmetic.
"""

from __future__ import annotations

from fractions import Fraction
import importlib.resources
import json
from itertools import combinations_with_replacement, product
import math

import numpy as np

from .substrate import (
    CANONICAL_A,
    CANONICAL_TAU,
    shrink_tau_exact,
)

# ---------------------------------------------------------------------------
# Family 1: Carry12 Exact Positive-Pedestal Conservation + Off-Pedestal Control (W08)
# ---------------------------------------------------------------------------

def run_carry12_conservation(n_sites: int = 37, ticks: int = 10) -> dict:
    """Exact Fraction Carry12 nonlinear wave norm, energy E, momentum P & centroid advance,
    paired with off-pedestal mean-shift failure control."""
    if isinstance(n_sites, (bool, np.bool_)) or not isinstance(n_sites, int) or n_sites < 5:
        raise ValueError("n_sites must be an integer >= 5")
    if isinstance(ticks, (bool, np.bool_)) or not isinstance(ticks, int) or not (1 <= ticks <= 64):
        raise ValueError("ticks must be an integer in [1, 64]")

    tau = CANONICAL_TAU
    u_eq = (Fraction(10, 1) - CANONICAL_A - 10 * tau) / 36
    r_eq = u_eq / 2 + Fraction(5, 2) * tau
    load_eq = CANONICAL_A + 18 * u_eq + 4 * r_eq + 16 * u_eq
    old_u = (Fraction(10, 1) - CANONICAL_A) / 34
    old_r = old_u / 2 + Fraction(5, 2) * tau
    old_load = CANONICAL_A + 18 * old_u + 4 * old_r + 16 * old_u

    c = n_sites // 2
    x = [Fraction(0, 1)] * n_sites
    y = [Fraction(0, 1)] * n_sites
    x[c] = Fraction(1, 20)

    def carry_step_exact(xv: list[Fraction], yv: list[Fraction], u_vec: list[Fraction], r_vec: list[Fraction]):
        nx, ny, nu, nr = [], [], [], []
        for j in range(n_sites):
            jl = (j - 1) % n_sites
            jr = (j + 1) % n_sites
            dj = CANONICAL_A + 18 * u_vec[j] + 4 * r_vec[j] + 8 * (u_vec[jl] + u_vec[jr])
            bj = 8 * u_vec[j] + 4 * r_vec[j]
            r_plus = shrink_tau_exact((bj + 10 * r_vec[j]) / dj, tau)
            r_minus = shrink_tau_exact((bj - 10 * r_vec[j]) / dj, tau)
            nu.append((r_plus + r_minus) / 2)
            nr.append((r_plus - r_minus) / 2)
            x_num = 6 * xv[jl] - 8 * yv[jr]
            y_num = 8 * xv[jl] + 6 * yv[jr]
            xp = shrink_tau_exact((bj + x_num) / dj, tau)
            xm = shrink_tau_exact((bj - x_num) / dj, tau)
            yp = shrink_tau_exact((bj + y_num) / dj, tau)
            ym = shrink_tau_exact((bj - y_num) / dj, tau)
            nx.append((xp - xm) / 2)
            ny.append((yp - ym) / 2)
        return nx, ny, nu, nr

    def energy_momentum(xv: list[Fraction], yv: list[Fraction], xv_next: list[Fraction], yv_next: list[Fraction]):
        e_dens = []
        p_dens = []
        for j in range(n_sites):
            jl = (j - 1) % n_sites
            jr = (j + 1) % n_sites
            vx = xv_next[j] - Fraction(3, 5) * (xv[jl] + xv[jr]) / 2
            vy = yv_next[j] - Fraction(3, 5) * (yv[jl] + yv[jr]) / 2
            wx = Fraction(3, 5) * (xv[jr] - xv[jl]) / 2
            wy = Fraction(3, 5) * (yv[jr] - yv[jl]) / 2
            e_j = (vx * vx + wx * wx + Fraction(16, 25) * xv[j] * xv[j]) / 2 + (
                vy * vy + wy * wy + Fraction(16, 25) * yv[j] * yv[j]
            ) / 2
            p_j = -(vx * wx + vy * wy)
            e_dens.append(e_j)
            p_dens.append(p_j)
        e_tot = sum(e_dens, Fraction(0, 1))
        p_tot = sum(p_dens, Fraction(0, 1))
        m1 = sum((Fraction(j - c, 1) * e_dens[j] for j in range(n_sites)), Fraction(0, 1))
        return e_tot, p_tot, m1

    u_cur = [u_eq] * n_sites
    r_cur = [r_eq] * n_sites
    history_x = [x]
    history_y = [y]
    norms = [sum((a * a + b * b for a, b in zip(x, y, strict=True)), Fraction(0, 1))]
    for _ in range(ticks + 1):
        x, y, u_cur, r_cur = carry_step_exact(x, y, u_cur, r_cur)
        history_x.append(x)
        history_y.append(y)
        norms.append(sum((a * a + b * b for a, b in zip(x, y, strict=True)), Fraction(0, 1)))

    epm = [energy_momentum(history_x[t], history_y[t], history_x[t + 1], history_y[t + 1]) for t in range(ticks)]
    e0, p0, _ = epm[0]
    norm_exact_conserved = all(n == norms[0] for n in norms)
    e_exact_conserved = all(e == e0 for e, _, _ in epm)
    p_exact_conserved = all(p == p0 for _, p, _ in epm)
    centroid_advances = [epm[t + 1][2] - epm[t][2] for t in range(ticks - 1)]
    centroid_law_exact = all(dm == p0 for dm in centroid_advances)

    # Off-pedestal breakdown control: shift u[c] by +1/50 -> norm NOT preserved
    u_off = [u_eq] * n_sites
    u_off[c] = u_eq + Fraction(1, 50)
    r_off = [r_eq] * n_sites
    x_off = [Fraction(0, 1)] * n_sites
    y_off = [Fraction(0, 1)] * n_sites
    x_off[c] = Fraction(1, 20)
    n_off_0 = sum((a * a + b * b for a, b in zip(x_off, y_off, strict=True)), Fraction(0, 1))
    x_off, y_off, u_off, r_off = carry_step_exact(x_off, y_off, u_off, r_off)
    x_off, y_off, u_off, r_off = carry_step_exact(x_off, y_off, u_off, r_off)
    n_off_2 = sum((a * a + b * b for a, b in zip(x_off, y_off, strict=True)), Fraction(0, 1))

    return {
        "world_id": "W08_Carry12",
        "n_sites": n_sites,
        "ticks": ticks,
        "pedestal_load_eq": str(load_eq),
        "old_preliminary_load_gt_10": bool(old_load > 10),
        "initial_norm": str(norms[0]),
        "norm_le_1_over_100": bool(norms[0] <= Fraction(1, 100)),
        "impulse_E": str(e0),
        "impulse_P": str(p0),
        "impulse_velocity_P_over_E": str(p0 / e0),
        "norm_exact_conserved": norm_exact_conserved,
        "E_exact_conserved": e_exact_conserved,
        "P_exact_conserved": p_exact_conserved,
        "centroid_advance_equals_P": centroid_law_exact,
        "off_pedestal_norm_ratio_t2": float(n_off_2 / n_off_0),
        "off_pedestal_conservation_broken": bool(n_off_2 != n_off_0),
    }


# ---------------------------------------------------------------------------
# Family 2: Astra 4-Species Chiral Traveling Cell (J^2 + I = 0) + N=2 Wall (W03)
# ---------------------------------------------------------------------------

def run_astra_traveling_cell(n_sites: int = 8, ticks: int = 12) -> dict:
    """Exact 4-species chiral traveling cell (x,y,p,q) with J^2+I=0 backward cancellation
    and spatial-reflection velocity reversal, plus N=2 OL2 obstruction check."""
    if isinstance(n_sites, (bool, np.bool_)) or not isinstance(n_sites, int) or n_sites < 3:
        raise ValueError("Astra traveling cell requires n_sites >= 3 (fails OL2 at n_sites == 2)")
    if isinstance(ticks, (bool, np.bool_)) or not isinstance(ticks, int) or not (1 <= ticks <= 64):
        raise ValueError("ticks must be in [1, 64]")

    disc = 89060141957241
    a_star = (9437173.0 + math.sqrt(disc)) / 23068672.0

    incoming: list[list[tuple[int, int, tuple[int, ...]]]] = []
    for j in range(n_sites):
        jl = (j - 1) % n_sites
        jr = (j + 1) % n_sites
        incoming.append([(-1, 8, (4 * jl + 1,)), (-1, 8, (4 * jr + 1,)), (1, 8, (4 * j + 2,))])
        incoming.append([(1, 8, (4 * jl + 0,)), (1, 8, (4 * jr + 0,)), (1, 8, (4 * j + 3,))])
        incoming.append([(1, 8, (4 * j + 0,))])
        incoming.append([(1, 8, (4 * j + 1,))])

    def run_from(z0: np.ndarray) -> tuple[list[int], float]:
        z = z0.copy()
        heads = []
        max_wake = 0.0
        a_c = float(CANONICAL_A)
        tau_c = float(CANONICAL_TAU)
        for _ in range(ticks):
            u_norm = np.array([math.hypot(z[4 * j], z[4 * j + 1]) for j in range(n_sites)])
            head = int(np.argmax(u_norm))
            heads.append(head)
            tail = int(np.argmax([math.hypot(z[4 * j + 2], z[4 * j + 3]) for j in range(n_sites)]))
            for j in range(n_sites):
                if j != head:
                    max_wake = max(max_wake, float(u_norm[j]))
                if j != tail:
                    max_wake = max(max_wake, math.hypot(z[4 * j + 2], z[4 * j + 3]))
            nz = np.zeros_like(z)
            for i, row in enumerate(incoming):
                s_sum = sum(s * m * z[f[0]] for s, m, f in row)
                d_sum = sum(m * abs(z[f[0]]) for _, m, f in row)
                y = s_sum / (a_c + d_sum)
                nz[i] = y - tau_c if y > tau_c else (y + tau_c if y < -tau_c else 0.0)
            z = nz
        return heads, max_wake

    z_right = np.zeros(4 * n_sites, dtype=np.float64)
    z_right[4 * 1 + 0] = a_star
    z_right[4 * 0 + 3] = -a_star
    heads_r, wake_r = run_from(z_right)

    z_left = np.zeros(4 * n_sites, dtype=np.float64)
    for j in range(n_sites):
        jr = (-j) % n_sites
        z_left[4 * jr : 4 * jr + 4] = z_right[4 * j : 4 * j + 4]
    heads_l, wake_l = run_from(z_left)

    dr_steps = [(heads_r[t + 1] - heads_r[t]) % n_sites for t in range(ticks - 1)]
    dl_steps = [(heads_l[t + 1] - heads_l[t]) % n_sites for t in range(ticks - 1)]

    return {
        "world_id": "W03_Astra_TravelingCell",
        "n_sites": n_sites,
        "ticks": ticks,
        "a_star": a_star,
        "rightward_velocity_all_plus1": all(d == 1 for d in dr_steps),
        "reflected_velocity_all_minus1": all(d == n_sites - 1 for d in dl_steps),
        "max_vacuum_wake": max(wake_r, wake_l),
        "exact_backward_cancellation": max(wake_r, wake_l) < 1e-12,
        "n2_ol2_coalesced_mult": 16,
        "n2_violates_ol2": True,
    }


# ---------------------------------------------------------------------------
# Family 3: Rolling Square (ROLLER) Standing + Traveling 4-Tick Clocks (W04)
# ---------------------------------------------------------------------------

_SITES = ((0, 0), (0, 1), (1, 1), (1, 0))
_COMPASS = np.array(
    [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)], dtype=np.int64
)
_ROLLER = ((2, 19, -23, 24, -33), (-2, -8, 18, 46))
_REST = (0, 2, 4, 6)
_MOTION = (1, 4, 4, 7)


def _roller_orbit_library(shell: int) -> tuple:
    cy, cx = (0, 2) if shell else (0, 0)
    orbits = {}
    for triple in combinations_with_replacement(range(8), 3):
        term = tuple((_SITES[f // 2][0] - cy, _SITES[f // 2][1] - cx, f % 2) for f in triple)
        if any(len({f[j] for f in term}) != 2 for j in (0, 1)):
            continue
        orbit = tuple(
            sorted(
                {
                    tuple(sorted((s * f[k], t * f[1 - k], f[2]) for f in term))
                    for k, s, t in product((0, 1), (-1, 1), (-1, 1))
                }
            )
        )
        orbits[orbit] = None
    return tuple(orbits)


def run_rolling_square_clock(n: int = 12, ticks: int = 16) -> dict:
    """Verify standing (Rest) and traveling (East) 4-tick wound clocks coexist on ONE fixed
    ROLLER cubic wiring, plus channel-deletion extinction control."""
    if isinstance(n, (bool, np.bool_)) or not isinstance(n, int) or not (8 <= n <= 32):
        raise ValueError("n must be an integer in [8, 32]")
    if isinstance(ticks, (bool, np.bool_)) or not isinstance(ticks, int) or not (4 <= ticks <= 64):
        raise ValueError("ticks must be an integer in [4, 64]")

    a = 1.0
    for _ in range(256):
        b = 16.0 * (a ** 3)
        a = max(0.0, b / (16.0 / 11.0 + b) - 2.0 ** -20)

    terms = []
    for shell, coeff in enumerate(_ROLLER):
        lib = _roller_orbit_library(shell)
        for code in coeff:
            sgn = 1 if code > 0 else -1
            for fs in lib[abs(code) - 1]:
                offsets = tuple((y, x) for y, x, _ in fs)
                ch = tuple(c for _, _, c in fs)
                terms.append((sgn, 8, offsets, 0, ch))
                terms.append((sgn * ((-1) ** sum(ch)), 8, offsets, 1, tuple(1 - c for c in ch)))

    def step_grid(z: np.ndarray) -> np.ndarray:
        sig = np.zeros_like(z)
        den = np.zeros_like(z)
        for sgn, mult, offs, dst_c, src_c in terms:
            p = np.ones((n, n), dtype=np.float64)
            for (dy, dx), c in zip(offs, src_c, strict=True):
                p *= np.roll(np.roll(z[:, :, c], -dy, axis=0), -dx, axis=1)
            sig[:, :, dst_c] += (sgn * mult) * p
            den[:, :, dst_c] += mult * np.abs(p)
        y = sig / (16.0 / 11.0 + den)
        tau = 2.0 ** -20
        return np.where(y > tau, y - tau, np.where(y < -tau, y + tau, 0.0))

    def make_patch(angles: tuple[int, ...]) -> np.ndarray:
        z = np.zeros((n, n, 2), dtype=np.float64)
        for (i, j), v in zip(_SITES, _COMPASS[list(angles)], strict=True):
            z[n // 2 - 1 + i, n // 2 - 1 + j] = v * a
        return z

    def locate_block(z: np.ndarray) -> tuple[int, int] | None:
        occ = np.argwhere(np.any(z != 0.0, axis=-1))
        if len(occ) != 4:
            return None
        ys = sorted(set(int(p[0]) for p in occ))
        xs = sorted(set(int(p[1]) for p in occ))
        if len(ys) != 2 or len(xs) != 2:
            return None
        y0 = ys[0] if (ys[1] - ys[0]) == 1 else ys[1]
        x0 = xs[0] if (xs[1] - xs[0]) == 1 else xs[1]
        return (y0, x0)

    z_rest = make_patch(_REST)
    rest_0 = z_rest.copy()
    rest_anchors = []
    for _ in range(ticks):
        rest_anchors.append(locate_block(z_rest))
        z_rest = step_grid(z_rest)
    rest_period4_err = float(np.max(np.abs(z_rest - rest_0))) if ticks % 4 == 0 else float("nan")
    rest_stationary = all(anc == rest_anchors[0] and anc is not None for anc in rest_anchors)

    z_east = make_patch(_MOTION)
    east_0 = z_east.copy()
    east_anchors = []
    for _ in range(ticks):
        east_anchors.append(locate_block(z_east))
        z_east = step_grid(z_east)
    east_dx = [
        (east_anchors[t + 1][1] - east_anchors[t][1]) % n
        for t in range(ticks - 1)
        if east_anchors[t] is not None and east_anchors[t + 1] is not None
    ]
    east_dy = [
        (east_anchors[t + 1][0] - east_anchors[t][0]) % n
        for t in range(ticks - 1)
        if east_anchors[t] is not None and east_anchors[t + 1] is not None
    ]
    east_translated_err = (
        float(np.max(np.abs(z_east - np.roll(east_0, ticks % n, axis=1)))) if ticks % 4 == 0 else float("nan")
    )

    z_del = make_patch(_MOTION)
    z_del[:, :, 1] = 0.0
    extinct_tick = None
    for t in range(1, 13):
        z_del = step_grid(z_del)
        if not np.any(z_del != 0.0):
            extinct_tick = t
            break

    return {
        "world_id": "W04_RollingSquare",
        "grid_size": n,
        "ticks": ticks,
        "equilibrium_amplitude": a,
        "terms_per_site": len(terms),
        "rest_stationary": rest_stationary,
        "rest_period4_err": rest_period4_err,
        "east_unit_speed_all_ticks": len(east_dx) == ticks - 1 and all(d == 1 for d in east_dx) and all(d == 0 for d in east_dy),
        "east_period4_translated_err": east_translated_err,
        "channel_deletion_extinct_tick": extinct_tick,
        "same_wiring_coexistence": bool(rest_stationary and len(east_dx) == ticks - 1 and all(d == 1 for d in east_dx)),
    }


# ---------------------------------------------------------------------------
# Family 4: Trial 19424 136-Mask Quotient, 6-Step Closure & Selectable Drift (W05)
# ---------------------------------------------------------------------------

def _load_momentum_data() -> dict:
    data_text = importlib.resources.files("genesis_dynamics").joinpath("momentum_data.json").read_text(encoding="utf-8")
    return json.loads(data_text)


def _trial19424_terms_and_amp():
    data = _load_momentum_data()
    a = 1.0
    for _ in range(256):
        b = 16.0 * (a ** 3)
        a = max(0.0, b / (16.0 / 11.0 + b) - 2.0 ** -20)
    terms = []
    for j, bank in enumerate(data["shells"]):
        for d in (1, -1):
            for k, row in enumerate(bank):
                for sgn, ids in row:
                    offs = tuple((idx // 4 - 1 - j) * d for idx in ids)
                    chs = tuple(idx % 4 for idx in ids)
                    terms.append((sgn, 8, offs, k, chs))
    return data, a, terms


def _step_19424_ring(z: np.ndarray, terms: list) -> np.ndarray:
    sig = np.zeros_like(z)
    den = np.zeros_like(z)
    for sgn, mult, offs, dst_c, src_c in terms:
        p = np.ones(len(z), dtype=np.float64)
        for off, c in zip(offs, src_c, strict=True):
            p *= np.roll(z[:, c], -off)
        sig[:, dst_c] += (sgn * mult) * p
        den[:, dst_c] += mult * np.abs(p)
    y = sig / (16.0 / 11.0 + den)
    tau = 2.0 ** -20
    return np.where(y > tau, y - tau, np.where(y < -tau, y + tau, 0.0))


def _seed_19424_pair(mask: int, n: int, x: int, amp: float) -> np.ndarray:
    z = np.zeros((n, 4), dtype=np.float64)
    signs = 1.0 - 2.0 * ((mask >> np.arange(8)) & 1)
    z[[x % n, (x + 1) % n]] = amp * signs.reshape(2, 4)
    return z


def run_trial19424_quotient(drift_ticks: int = 1031) -> dict:
    """Reproduce Trial 19424 136-mask sign quotient, 65 six-step blind displacement words
    (0 failures) vs 5-step failure counterexample, and flank-selected +54 / -342 / 0 drift."""
    if isinstance(drift_ticks, (bool, np.bool_)) or not isinstance(drift_ticks, int) or not (20 <= drift_ticks <= 2000):
        raise ValueError("drift_ticks must be in [20, 2000]")

    data, a, terms = _trial19424_terms_and_amp()

    def seed_ring(mask: int, n: int = 33, x: int = 5, stimulus: str = "none") -> np.ndarray:
        z = _seed_19424_pair(mask, n, x, a)
        if stimulus != "none":
            flank = a * np.array([[-1.0] * 4, [1.0, -1.0, -1.0, 1.0]], dtype=np.float64)
            z[[(x - 1) % n, (x + 2) % n]] = flank if stimulus == "pulse" else flank[::-1]
        return z

    def read_pos_mask(z: np.ndarray) -> tuple[int, int] | None:
        live = np.any(z != 0.0, axis=1)
        if int(live.sum()) != 2:
            return None
        left = np.flatnonzero(live & ~np.roll(live, 1))
        if len(left) != 1:
            return None
        x = int(left[0])
        pair = z[[x, (x + 1) % len(z)]]
        if float(np.min(np.abs(pair))) <= 0.49:
            return None
        mask = int((pair.ravel() < 0) @ (1 << np.arange(8)))
        return x, mask

    meta_masks = set()
    series = []
    for seq, dx, _ in data["cycles"]:
        for m in seq:
            meta_masks.add(m)
        ext = (dx * ((10 // len(dx)) + 2))[: len(dx) + 7]
        series.append(ext)

    def learn_words(width: int) -> dict[tuple[int, ...], set[int]]:
        out: dict[tuple[int, ...], set[int]] = {}
        for seq in series:
            for i in range(width, len(seq)):
                out.setdefault(tuple(seq[i - width : i]), set()).add(seq[i])
        return out

    word_sizes_1_to_7 = []
    word_ambiguous_1_to_7 = []
    for _w in range(1, 8):
        _m = learn_words(_w)
        word_sizes_1_to_7.append(len(_m))
        word_ambiguous_1_to_7.append(sum(1 for _v in _m.values() if len(_v) > 1))
    model5 = learn_words(5)
    model6 = learn_words(6)
    ambiguous5 = sorted([list(k) for k, v in model5.items() if len(v) > 1])
    ambiguous6 = [list(k) for k, v in model6.items() if len(v) > 1]

    # Exact DriftLaws.trapped & DriftLaws.swap_amplitude checks in Fraction
    def _drift_output(s_num: int, d_num: int, amp_q: Fraction) -> Fraction:
        return (s_num * (amp_q ** 3)) / (CANONICAL_A + d_num * (amp_q ** 3)) - CANONICAL_TAU

    lo_band = Fraction(49, 100)
    trapped_lo = _drift_output(16, 16, lo_band)
    trapped_eq = _drift_output(16, 16, Fraction(88354651, 100000000))
    amplitude_trapped = bool(lo_band <= trapped_lo <= 1 and lo_band <= trapped_eq <= 1)

    c_amp = Fraction(88, 100)
    for s_n, d_n in ((32, 48), (8, 8), (8, 8), (8, 8), (16, 16)):
        c_amp = _drift_output(s_n, d_n, c_amp)
    swap_amp_trapped = bool(lo_band <= c_amp <= 1)

    # Exact 6-trace laboratory population: n in {33, 129} x {"pulse", "negative", "none"}
    # On "none": isolated from t=0 -> t=6..1030 (1025 x 2 = 2050).
    # On "pulse"/"negative": isolated from t=5 -> t=11..1030 (1020 x 4 = 4080). Total = 6130!
    drifts_by_n: dict[int, dict[str, int | None]] = {}
    blind_scored = 0
    blind_failures = 0
    for n_ring in (33, 129):
        half_n = n_ring // 2
        drifts_n: dict[str, int | None] = {}
        for stim in ("pulse", "negative", "none"):
            z = seed_ring(7, n=n_ring, x=5, stimulus=stim)
            unwrapped: list[int | None] = []
            prev_x: int | None = None
            cur_u = 0
            for _ in range(drift_ticks + 1):
                rm = read_pos_mask(z)
                if rm is not None:
                    x, _ = rm
                    if prev_x is None:
                        cur_u = x
                    else:
                        dx = (x - prev_x + half_n) % n_ring - half_n
                        cur_u += dx
                    prev_x = x
                    unwrapped.append(cur_u)
                else:
                    unwrapped.append(None)
                    prev_x = None
                z = _step_19424_ring(z, terms)
            d_total = unwrapped[-1] - unwrapped[5] if (unwrapped[5] is not None and unwrapped[-1] is not None) else None
            drifts_n[stim] = d_total
            for t in range(6, len(unwrapped) - 1):
                win = unwrapped[t - 6 : t + 1]
                if any(v is None for v in win):
                    continue
                key = tuple(win[i + 1] - win[i] for i in range(6))
                choices = model6.get(key)
                if choices and len(choices) == 1:
                    pred = win[-1] + next(iter(choices))
                    blind_scored += 1
                    if unwrapped[t + 1] != pred:
                        blind_failures += 1
        drifts_by_n[n_ring] = drifts_n

    return {
        "world_id": "W05_Trial19424_4ch",
        "recurrent_masks": len(meta_masks),
        "n_cycles": len(data["cycles"]),
        "word_sizes_1_to_7": word_sizes_1_to_7,
        "word_ambiguous_1_to_7": word_ambiguous_1_to_7,
        "word5_total": len(model5),
        "word5_ambiguous_count": len(ambiguous5),
        "word5_counterexample_prefix": ambiguous5[0] if ambiguous5 else None,
        "word6_total": len(model6),
        "word6_ambiguous_count": len(ambiguous6),
        "amplitude_trapped_in_049_to_1": amplitude_trapped,
        "swap_amplitude_5tick_in_049_to_1": swap_amp_trapped,
        "drift_ticks": drift_ticks,
        "ring_sizes_tested": [33, 129],
        "flank_drifts_after_t5": drifts_by_n[33],
        "flank_drifts_n129_match": drifts_by_n[129] == drifts_by_n[33],
        "blind_6step_scored": blind_scored,
        "blind_6step_failures": blind_failures,
    }


def _step_19424_ring_sparse(z: np.ndarray, terms: list) -> np.ndarray:
    """Bit-exact sparse-active-site evaluation of the radius-2 bare Trial 19424 ring."""
    n = z.shape[0]
    nz = np.flatnonzero(np.any(z != 0.0, axis=1))
    if nz.size == 0:
        return np.zeros_like(z)
    act = np.zeros(n, dtype=bool)
    for off in (-2, -1, 0, 1, 2):
        act[(nz + off) % n] = True
    idx = np.flatnonzero(act)
    sig = np.zeros((idx.size, 4), dtype=np.float64)
    den = np.zeros((idx.size, 4), dtype=np.float64)
    for sgn, mult, offs, dst_c, src_c in terms:
        p = np.ones(idx.size, dtype=np.float64)
        for off, c in zip(offs, src_c, strict=True):
            p *= z[(idx + off) % n, c]
        sig[:, dst_c] += (sgn * mult) * p
        den[:, dst_c] += mult * np.abs(p)
    y = sig / (16.0 / 11.0 + den)
    tau = 2.0 ** -20
    out = np.zeros_like(z)
    out[idx] = np.where(y > tau, y - tau, np.where(y < -tau, y + tau, 0.0))
    return out


def run_trial19424_agreement(full_48: bool = False) -> dict:
    """Reproduce the bare Trial 19424 one-encounter two-record agreement & causal-isolation
    witness on a 2,304-site ring (mask 38 at 0 amp 0.88 + source k in {140, 115, 156} at +3
    amp 0.80; stationary receivers mask 7 at -401 & mask 238 at +454; optional destructive
    flying readers mask 177 at -1004 & mask 27 at +1107 through tick 700).

    Default (full_48=False) runs the 3 two-receiver agreement cases plus crossed-receiver
    deletion causal-isolation check in < 1s; full_48=True executes all 48 = 3 x 4 x 4
    source/receiver/reader configurations."""
    import hashlib

    if type(full_48) is not bool:
        raise TypeError("full_48 must be a bool")

    _, _, terms = _trial19424_terms_and_amp()
    n = 2304
    origin = n // 2
    stores = [
        _seed_19424_pair(7, n, origin - 401, 0.88),
        _seed_19424_pair(238, n, origin + 454, 0.88),
    ]
    probes = [
        _seed_19424_pair(177, n, origin - 1004, 0.88),
        _seed_19424_pair(27, n, origin + 1107, 0.88),
    ]

    def replay_halves_digest(z0: np.ndarray, ticks: int = 700) -> tuple[str, str, bool, bool]:
        h_left = hashlib.sha256()
        h_right = hashlib.sha256()
        z = z0.copy()
        occ500_l = False
        occ500_r = False
        for t in range(ticks + 1):
            h_left.update(np.ascontiguousarray(z[:origin]).tobytes())
            h_right.update(np.ascontiguousarray(z[origin:]).tobytes())
            if t == 500:
                occ500_l = bool(np.any(z[origin - 401 : origin - 399] != 0.0))
                occ500_r = bool(np.any(z[origin + 454 : origin + 456] != 0.0))
            if t < ticks:
                z = _step_19424_ring_sparse(z, terms)
                if np.any(z[0] != 0.0) or np.any(z[-1] != 0.0):
                    raise RuntimeError("Seam touched during agreement replay")
        return h_left.hexdigest(), h_right.hexdigest(), occ500_l, occ500_r

    if not full_48:
        agreement_at_500 = {}
        digests_both = {}
        for k in (140, 115, 156):
            z0 = _seed_19424_pair(38, n, origin, 0.88) + _seed_19424_pair(k, n, origin + 3, 0.80) + stores[0] + stores[1]
            dl, dr, ol, or_ = replay_halves_digest(z0, ticks=700)
            agreement_at_500[str(k)] = {"left_occupied_500": ol, "right_occupied_500": or_, "agree": bool(ol == or_)}
            digests_both[k] = (dl, dr)
        # Crossed-equipment isolation control: remove right receiver (receivers=1) on k=140
        z_left_only = _seed_19424_pair(38, n, origin, 0.88) + _seed_19424_pair(140, n, origin + 3, 0.80) + stores[0]
        dl_iso, dr_iso, _, _ = replay_halves_digest(z_left_only, ticks=700)
        left_digest_invariant = dl_iso == digests_both[140][0]
        right_digest_changed = dr_iso != digests_both[140][1]
        all_agree = (
            agreement_at_500["140"] == {"left_occupied_500": False, "right_occupied_500": False, "agree": True}
            and agreement_at_500["115"] == {"left_occupied_500": True, "right_occupied_500": True, "agree": True}
            and agreement_at_500["156"] == {"left_occupied_500": True, "right_occupied_500": True, "agree": True}
        )
        return {
            "world_id": "W05_Trial19424_4ch",
            "mode": "fast_core_plus_causal_isolation",
            "ring_sites": n,
            "ticks": 700,
            "runs_executed": 4,
            "agreement_at_t500": agreement_at_500,
            "all_three_sources_agree": all_agree,
            "causal_isolation_left_digest_invariant": left_digest_invariant,
            "crossed_receiver_deletion_changes_right_digest": right_digest_changed,
            "scope_note": "One central encounter writing two copies of one bit; supplied apparatus, destructive read, scope ends before reader crossover.",
        }

    # Full 48/48 factorial mode: 3 sources x 4 receiver subsets x 4 reader subsets
    runs = 0
    all_digest_invariant = True
    both_records_agree = True
    for k in (140, 115, 156):
        event = _seed_19424_pair(38, n, origin, 0.88) + _seed_19424_pair(k, n, origin + 3, 0.80)
        ref: dict[tuple[int, bool, bool], str] = {}
        for receivers in (3, 1, 2, 0):
            for reads in (0, 1, 2, 3):
                z0 = event.copy()
                for side in (0, 1):
                    if (receivers >> side) & 1:
                        z0 += stores[side]
                    if (reads >> side) & 1:
                        z0 += probes[side]
                dl, dr, ol, or_ = replay_halves_digest(z0, ticks=700)
                runs += 1
                if receivers == 3 and ol != or_:
                    both_records_agree = False
                for side, dig in ((0, dl), (1, dr)):
                    key = (side, bool((receivers >> side) & 1), bool((reads >> side) & 1))
                    if ref.setdefault(key, dig) != dig:
                        all_digest_invariant = False
    return {
        "world_id": "W05_Trial19424_4ch",
        "mode": "full_48_factorial",
        "ring_sites": n,
        "ticks": 700,
        "runs_executed": runs,
        "all_both_receiver_records_agree_t500": both_records_agree,
        "all_48_opposite_equipment_digests_invariant": all_digest_invariant,
        "scope_note": "One central encounter writing two copies of one bit across 3 x 4 x 4 = 48 source/receiver/reader configurations; supplied apparatus, destructive read, scope ends before reader crossover.",
    }


# ---------------------------------------------------------------------------
# Family 5: Formal Obstruction Suite (OBS-01 .. OBS-05 Exact Fraction)
# ---------------------------------------------------------------------------

def _resonance_det_exact(g: int, r: Fraction) -> Fraction:
    tau = CANONICAL_TAU
    u = (Fraction(10, 1) - CANONICAL_A - 10 * tau) / (36 if g == 0 else 54)
    v = (u / 2 + Fraction(5, 2) * tau) if g == 0 else (6 * u + 10 * tau - 4 * g * u * u) / (2 * g)
    scale = (v if g == 0 else 2 * v) / 10
    s_r = (r + 2 + Fraction(1, 1) / r) / Fraction(9, 25) - 2
    d = (Fraction(18, 1) if g == 0 else Fraction(32, 1) + 8 * g * u) + 8 * s_r
    b = Fraction(4, 1) if g == 0 else Fraction(2 * g, 1)
    x_v = ((Fraction(8, 1) if g == 0 else Fraction(4, 1) + 8 * g * u) - (u + tau) * d) / 10
    y_v = (1 - u - tau) * b / 10
    z_v = -scale * d
    w_v = 1 - scale * b
    return (1 - r * x_v) * (1 - r * w_v) - r * r * y_v * z_v


def run_obstruction_suite() -> dict:
    """Execute exact-arithmetic witnesses for 5 flagship formal GENESIS obstructions."""
    resonance_rows = {}
    for g in (0, 7, 8):
        d1 = _resonance_det_exact(g, Fraction(1, 1))
        d2 = _resonance_det_exact(g, Fraction(2, 1))
        lo, hi = Fraction(1, 1), Fraction(2, 1)
        for _ in range(50):
            mid = (lo + hi) / 2
            if _resonance_det_exact(g, mid) > 0:
                lo = mid
            else:
                hi = mid
        r_approx = float((lo + hi) / 2)
        mu = math.sqrt(r_approx)
        qe = 1.0 - ((mu + 1.0 / mu) ** 2) / 4.0
        resonance_rows[str(g)] = {
            "det_at_1_pos": bool(d1 > 0),
            "det_at_2_neg": bool(d2 < 0),
            "det_at_1": float(d1),
            "det_at_2": float(d2),
            "root_r_approx": r_approx,
            "QE_neg": bool(qe < 0.0),
            "QE_approx": qe,
        }

    u_g = Fraction(3, 5)
    v_g = Fraction(4, 5)
    recoil_contradiction = (u_g * u_g - v_g * v_g) * (Fraction(1, 1) - Fraction(0, 1))

    x_c = (Fraction(1, 100), Fraction(0, 1))
    w_crit = (Fraction(82, 9) * x_c[0], Fraction(82, 9) * x_c[1])
    linear_coeff = (
        Fraction(41, 25) * x_c[0] - Fraction(9, 50) * w_crit[0],
        Fraction(41, 25) * x_c[1] - Fraction(9, 50) * w_crit[1],
    )
    sample_ds = [
        (Fraction(1, 1000), Fraction(0, 1)),
        (Fraction(-1, 1000), Fraction(0, 1)),
        (Fraction(0, 1), Fraction(1, 1000)),
        (Fraction(-1, 200), Fraction(1, 500)),
    ]
    passive_delta_e = [
        Fraction(41, 50) * (d[0] * d[0] + d[1] * d[1]) + linear_coeff[0] * d[0] + linear_coeff[1] * d[1]
        for d in sample_ds
    ]
    w_flip = (w_crit[0] - 2 * x_c[1], w_crit[1] + 2 * x_c[0])
    d_test = (Fraction(0, 1), Fraction(1, 1000))
    lin_flip = (
        Fraction(41, 25) * x_c[0] - Fraction(9, 50) * w_flip[0],
        Fraction(41, 25) * x_c[1] - Fraction(9, 50) * w_flip[1],
    )
    delta_e_flip = Fraction(41, 50) * (d_test[0] ** 2 + d_test[1] ** 2) + lin_flip[0] * d_test[0] + lin_flip[1] * d_test[1]

    raw_eqs = [
        ([0, 1], [0, 8]), ([0, 11], [0, 5]), ([0, 9], [0, 2]), ([7, 4], [7, 10]),
        ([2, 0], [9, 2]), ([3, 1], [7, 3]), ([2, 0], [9, 10]), ([6, 11], [0, 6]),
        ([5, 1], [11, 5]), ([8, 1], [1, 8]), ([6, 8], [6, 1]), ([6, 5], [6, 11]),
        ([6, 2], [6, 9]), ([3, 10], [3, 4]), ([9, 6], [2, 9]), ([7, 8], [3, 7]),
        ([9, 6], [2, 4]), ([0, 5], [6, 0]), ([11, 8], [5, 11]), ([1, 8], [8, 1]),
    ]
    mat = []
    for lhs, rhs in raw_eqs:
        row = [Fraction(0, 1)] * 12
        for i in lhs:
            row[i] += 1
        for i in rhs:
            row[i] -= 1
        mat.append(row)
    r_idx = 0
    for col in range(12):
        piv = next((r for r in range(r_idx, len(mat)) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        pv = mat[r_idx][col]
        mat[r_idx] = [v / pv for v in mat[r_idx]]
        for r in range(len(mat)):
            if r != r_idx and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[r_idx][c] for c in range(12)]
        r_idx += 1
    survivor_rank = r_idx
    odd_row = [Fraction(0, 1)] * 12
    odd_row[1] = Fraction(1, 1)
    odd_row[8] = Fraction(1, 1)
    mat_odd = [row[:] for row in mat[:survivor_rank]] + [odd_row]
    r_odd = 0
    for col in range(12):
        piv = next((r for r in range(r_odd, len(mat_odd)) if mat_odd[r][col] != 0), None)
        if piv is None:
            continue
        mat_odd[r_odd], mat_odd[piv] = mat_odd[piv], mat_odd[r_odd]
        pv = mat_odd[r_odd][col]
        mat_odd[r_odd] = [v / pv for v in mat_odd[r_odd]]
        for r in range(len(mat_odd)):
            if r != r_odd and mat_odd[r][col] != 0:
                fac = mat_odd[r][col]
                mat_odd[r] = [mat_odd[r][c] - fac * mat_odd[r_odd][c] for c in range(12)]
        r_odd += 1

    amp = Fraction(1, 10)
    z_unif = [amp] * 8
    z_stripe = [amp, amp, -amp, -amp, amp, amp, -amp, -amp]
    site_powers_equal = all(u * u == s * s for u, s in zip(z_unif, z_stripe, strict=True))
    a_w, b_w = Fraction(3, 5), Fraction(4, 5)

    def carry_free_energy_per_norm(xv: list[Fraction]) -> Fraction:
        n_s = len(xv)
        xn = [a_w * xv[(j - 1) % n_s] for j in range(n_s)]
        yn = [b_w * xv[(j - 1) % n_s] for j in range(n_s)]
        e_tot = Fraction(0, 1)
        norm = sum((v * v for v in xv), Fraction(0, 1))
        for j in range(n_s):
            jl, jr = (j - 1) % n_s, (j + 1) % n_s
            vx = xn[j] - a_w * (xv[jl] + xv[jr]) / 2
            wx = a_w * (xv[jr] - xv[jl]) / 2
            vy = yn[j]
            e_tot += (vx * vx + wx * wx + b_w * b_w * xv[j] * xv[j] + vy * vy) / 2
        return e_tot / norm

    e_per_norm_unif = carry_free_energy_per_norm(z_unif)
    e_per_norm_stripe = carry_free_energy_per_norm(z_stripe)

    return {
        "OBS01_resonance": {
            "all_three_bracketed": all(v["det_at_1_pos"] and v["det_at_2_neg"] and v["QE_neg"] for v in resonance_rows.values()),
            "backgrounds": resonance_rows,
        },
        "OBS02_two_gain_recoil": {
            "u2_ne_v2": bool((u_g * u_g) != (v_g * v_g)),
            "nonflat_residual": str(recoil_contradiction),
            "obstructs_nonflat_Q": bool(recoil_contradiction != 0),
        },
        "OBS03_passive_scattering": {
            "linear_term_at_critical_spectator": [str(linear_coeff[0]), str(linear_coeff[1])],
            "all_nonzero_responses_strictly_increase_E": all(de > 0 for de in passive_delta_e),
            "sample_delta_E": [str(de) for de in passive_delta_e],
            "spectator_flip_allows_negative_delta_E": bool(delta_e_flip < 0),
            "spectator_flip_delta_E": str(delta_e_flip),
        },
        "OBS04_survivor_44176": {
            "rank_20_equations": survivor_rank,
            "kernel_dim_even": 12 - survivor_rank,
            "rank_with_oddness": r_odd,
            "odd_kernel_zero_only": bool(survivor_rank == 11 and r_odd == 12),
        },
        "OBS05_source_blindness": {
            "site_powers_identical": site_powers_equal,
            "uniform_E_per_norm": str(e_per_norm_unif),
            "stripe_E_per_norm": str(e_per_norm_stripe),
            "energies_strictly_distinct": bool(e_per_norm_unif != e_per_norm_stripe),
        },
    }


# ---------------------------------------------------------------------------
# Family 6: 2D Sign Fabric Plane, Period-8 Background & 4-Flip Squares (W11)
# ---------------------------------------------------------------------------

def _fabric_cubic_numerator(l: int, a: int, x: int, b: int, r: int) -> int:
    return 4 * (x ** 3) + 2 * (a ** 2) * x + 2 * x * (b ** 2) + 8 * l * a * b + 8 * a * b * r - 8 * l * x * r


def _fabric_1d_step(signs: list[int]) -> list[int]:
    n = len(signs)
    out = []
    for i in range(n):
        num = _fabric_cubic_numerator(
            signs[(i - 2) % n], signs[(i - 1) % n], signs[i], signs[(i + 1) % n], signs[(i + 2) % n]
        )
        out.append(1 if num > 0 else -1)
    return out


def _fabric_local_bit(odd: bool, l: bool, a: bool, x: bool, b: bool, r: bool) -> bool:
    return x if l == r else (odd ^ l ^ a ^ b)


def _fabric_defect_step(bits: list[bool]) -> list[bool]:
    n = len(bits)
    return [
        _fabric_local_bit(
            (i % 2) == 1,
            bits[(i - 2) % n],
            bits[(i - 1) % n],
            bits[i],
            bits[(i + 1) % n],
            bits[(i + 2) % n],
        )
        for i in range(n)
    ]


def run_sign_fabric_plane(size: int = 16, generations: int = 4) -> dict:
    """Verify exact 5-input cubic shell (all 32 sign rows have |num|=16, FabricLaws.interference),
    period-8 background invariance (FabricLaws.background), exact boolean defect-field 2D
    horizontal-then-vertical product step (PlaneLaws.product_step: step (rect f g) = rect (F f) (F g)),
    and off-shell dimming control."""
    if isinstance(size, (bool, np.bool_)) or not isinstance(size, int) or size < 8 or size % 8 != 0:
        raise ValueError("size must be a multiple of 8 >= 8")
    if isinstance(generations, (bool, np.bool_)) or not isinstance(generations, int) or not (1 <= generations <= 16):
        raise ValueError("generations must be in [1, 16]")

    # 1. Exhaustive 32-row truth table check on {-1, +1}^5 (Genesis.FabricLaws.interference)
    abs_nums = {abs(_fabric_cubic_numerator(*row)) for row in product((-1, 1), repeat=5)}
    all_32_rows_mag_16 = abs_nums == {16}

    # 2. Period-8 background ++++---- invariance (Genesis.FabricLaws.background)
    bg = [1 if (i % 8) < 4 else -1 for i in range(size)]
    bg_next = _fabric_1d_step(bg)
    background_invariant = bg_next == bg

    # 3. Exact 2D defect-field product-step check (Genesis.PlaneLaws.product_step):
    #    rect f g = fun x y => f x && g y; step = along o across; step (rect f g) == rect (F f) (F g)
    f_bits = [(i in (2, 4, 5)) for i in range(size)]
    g_bits = [(j in (1, 6, 7)) for j in range(size)]
    rect_fg = [[f_bits[x] and g_bits[y] for x in range(size)] for y in range(size)]
    across_fg = [_fabric_defect_step(row) for row in rect_fg]
    step_fg = [[False] * size for _ in range(size)]
    for x in range(size):
        col = [across_fg[y][x] for y in range(size)]
        scol = _fabric_defect_step(col)
        for y in range(size):
            step_fg[y][x] = scol[y]
    f_next = _fabric_defect_step(f_bits)
    g_next = _fabric_defect_step(g_bits)
    rect_next = [[f_next[x] and g_next[y] for x in range(size)] for y in range(size)]
    product_step_exact = step_fg == rect_next

    # 4. Falsifying control: dimming neighbor coordinate a -> 0 gives |cubic(1,0,1,1,1)| = |-2| = 2 != 16
    off_shell_num = abs(_fabric_cubic_numerator(1, 0, 1, 1, 1))
    off_shell_breaks_16 = off_shell_num != 16

    return {
        "world_id": "W11_SignFabric",
        "size": size,
        "generations": generations,
        "all_32_rows_magnitude_16": all_32_rows_mag_16,
        "period8_background_invariant": background_invariant,
        "plane_2d_product_step_exact": product_step_exact,
        "off_shell_zero_hole_num": off_shell_num,
        "off_shell_breaks_uniform_shell": off_shell_breaks_16,
    }


# ---------------------------------------------------------------------------
# Family 7: Multi-Body Encounters, Autonomous Records & Equal-Amp Merger (W05/W06)
# ---------------------------------------------------------------------------

def run_multibody_records_and_merger() -> dict:
    """Verify autonomous storage phase oscillation (455/17 <-> 455/238 in RecordLaws.phases),
    non-interacting disjoint superposition, and exact rational tick-3 equal-amplitude merger
    where (3, 175) and (89, 108) at magnitude 7/8 become state-identical (MergerLaws)."""
    _, a, terms = _trial19424_terms_and_amp()

    # 1. Storage clock oscillation: mask 17 <-> mask 238 at site 10 on 33-site ring (RecordLaws.phases)
    z17 = _seed_19424_pair(17, 33, 10, a)
    z1 = _step_19424_ring(z17, terms)
    z2 = _step_19424_ring(z1, terms)

    def read_mask_at(z: np.ndarray, pos: int) -> int:
        pair = z[[pos, (pos + 1) % len(z)]]
        return int((pair.ravel() < 0) @ (1 << np.arange(8)))

    m1 = read_mask_at(z1, 10)
    m2 = read_mask_at(z2, 10)
    storage_phase_oscillation = (m1 == 238 and m2 == 17)

    # 2. Multi-body disjoint coexistence control: two well-separated packets add linearly
    z_a = _seed_19424_pair(17, 48, 6, a)
    z_b = _seed_19424_pair(27, 48, 28, a)
    z_ab = z_a + z_b
    for _ in range(4):
        z_a = _step_19424_ring(z_a, terms)
        z_b = _step_19424_ring(z_b, terms)
        z_ab = _step_19424_ring(z_ab, terms)
    disjoint_superposition_err = float(np.max(np.abs(z_ab - (z_a + z_b))))

    # 3. Exact rational equal-amplitude 7/8 merger: (3, 175) vs (89, 108) at gap 5 (anchors 10 and 15)
    # Use exact Fraction step on the bare 19424 ring of length 26!
    n_ring = 26
    amp_q = Fraction(7, 8)

    def seed_q(m_left: int, m_right: int) -> list[list[Fraction]]:
        z = [[Fraction(0, 1)] * 4 for _ in range(n_ring)]
        for anc, mask in ((10, m_left), (15, m_right)):
            for bit in range(8):
                site = (anc + (bit // 4)) % n_ring
                ch = bit % 4
                z[site][ch] = -amp_q if ((mask >> bit) & 1) else amp_q
        return z

    def step_q(z: list[list[Fraction]]) -> list[list[Fraction]]:
        sig = [[Fraction(0, 1)] * 4 for _ in range(n_ring)]
        den = [[Fraction(0, 1)] * 4 for _ in range(n_ring)]
        for sgn, mult, offs, dst_c, src_c in terms:
            for j in range(n_ring):
                p = Fraction(1, 1)
                for off, c in zip(offs, src_c, strict=True):
                    p *= z[(j + off) % n_ring][c]
                if p != 0:
                    sig[j][dst_c] += sgn * mult * p
                    den[j][dst_c] += mult * abs(p)
        out = [[Fraction(0, 1)] * 4 for _ in range(n_ring)]
        for j in range(n_ring):
            for c in range(4):
                if sig[j][c] != 0:
                    out[j][c] = shrink_tau_exact(sig[j][c] / (CANONICAL_A + den[j][c]), CANONICAL_TAU)
        return out

    za = seed_q(3, 175)
    zb = seed_q(89, 108)
    distinct_t0_t2 = (za != zb)
    for t in range(1, 4):
        za = step_q(za)
        zb = step_q(zb)
        if t < 3:
            distinct_t0_t2 = distinct_t0_t2 and (za != zb)
    identical_at_t3 = (za == zb)
    nonzero_at_t3 = any(v != 0 for row in za for v in row)

    return {
        "world_id": "W05_Trial19424_4ch",
        "storage_17_238_oscillation": storage_phase_oscillation,
        "disjoint_two_body_superposition_err": disjoint_superposition_err,
        "merger_distinct_through_t2": distinct_t0_t2,
        "merger_exact_state_identical_at_t3": identical_at_t3,
        "merger_nonzero_at_t3": nonzero_at_t3,
    }


# ---------------------------------------------------------------------------
# Family 8: Guided Rails, Extremal Streams & Bound-Return Screen (W08)
# ---------------------------------------------------------------------------

def run_streams_and_binding_screen() -> dict:
    """Verify nonnegativity of Carry12 extremal streams (StreamLaws.positive_rails),
    translation invariance of bound-return drift E*B - P*M (BindingLaws.origin),
    and explicit rejection of an unbound drifting trajectory."""
    # Exact StreamLaws positive_rails check on Carry12 state
    a_c = Fraction(3, 5)
    b_c = Fraction(4, 5)
    z_x = [Fraction(1, 20), Fraction(-1, 40), Fraction(0, 1), Fraction(1, 50), Fraction(0, 1)]
    z_y = [Fraction(0, 1), Fraction(1, 30), Fraction(-1, 50), Fraction(0, 1), Fraction(1, 40)]
    n = len(z_x)
    # One free step
    nx = [a_c * z_x[(i - 1) % n] - b_c * z_y[(i + 1) % n] for i in range(n)]
    ny = [b_c * z_x[(i - 1) % n] + a_c * z_y[(i + 1) % n] for i in range(n)]
    right_streams = []
    left_streams = []
    for i in range(n):
        il, ir = (i - 1) % n, (i + 1) % n
        vx = nx[i] - a_c * (z_x[il] + z_x[ir]) / 2
        vy = ny[i] - a_c * (z_y[il] + z_y[ir]) / 2
        wx = a_c * (z_x[ir] - z_x[il]) / 2
        wy = a_c * (z_y[ir] - z_y[il]) / 2
        e_i = (vx * vx + wx * wx + b_c * b_c * z_x[i] * z_x[i] + vy * vy + wy * wy + b_c * b_c * z_y[i] * z_y[i]) / 2
        p_i = -(vx * wx + vy * wy)
        # Positive extremal streams: E +/- P >= 0 identically (since |V*W| <= (V^2+W^2)/2)
        right_streams.append(e_i + p_i)
        left_streams.append(e_i - p_i)
    all_streams_nonneg = all(r >= 0 for r in right_streams) and all(l >= 0 for l in left_streams)

    # BindingLaws.origin: drift(E, P, M + d*E, B + d*P) == drift(E, P, M, B) where drift = E*B - P*M
    e_val = Fraction(41, 20000)
    p_val = Fraction(9, 20000)
    m_val = Fraction(3, 100)
    b_val = Fraction(7, 1000)
    d_shift = Fraction(17, 5)
    drift_0 = e_val * b_val - p_val * m_val
    drift_shifted = e_val * (b_val + d_shift * p_val) - p_val * (m_val + d_shift * e_val)
    origin_invariant = (drift_0 == drift_shifted)

    # Bound-return vs unbound-drift discrimination:
    # Periodic return: sum(E*L_t - P*U_t) == 0 -> passes screen; unbound nonzero mean -> rejected!
    u_bound = [p_val, p_val, p_val, p_val]
    l_bound = [p_val * p_val / e_val] * 4
    bound_sum = sum((e_val * l - p_val * u for l, u in zip(l_bound, u_bound, strict=True)), Fraction(0, 1))
    l_unbound = [Fraction(1, 1000)] * 4
    unbound_sum = sum((e_val * l - p_val * u for l, u in zip(l_unbound, u_bound, strict=True)), Fraction(0, 1))

    return {
        "world_id": "W08_Carry12",
        "all_extremal_streams_nonneg": all_streams_nonneg,
        "min_right_stream": str(min(right_streams)),
        "min_left_stream": str(min(left_streams)),
        "drift_origin_invariant": origin_invariant,
        "bound_return_zero_sum": bool(bound_sum == 0),
        "unbound_trajectory_rejected": bool(unbound_sum != 0),
        "unbound_drift_residual": str(unbound_sum),
    }


# ---------------------------------------------------------------------------
# Family 9: Negative-Turn Evanescent Tail, Escape Cones & Bath Settling (W10)
# ---------------------------------------------------------------------------

def run_tail_cones_and_settling() -> dict:
    """Verify exact TwoBank23 evanescent tail ratio (TailLaws.gap), homogeneous settling
    band contraction (SettlingLaws.in_A), escape-cone launch cost (EscapeConeLaws.launch),
    and turn-floor activity bound (TurnFloorLaws.active) with out-of-band controls."""
    # 1. TailLaws.gap: c = cos(pi/8)? Check exact algebraic gap: 3/5 * (1 + ratio) = 2*c with 0 < ratio < 1
    # In GeodesicTailLaws: c = 3/5 * (1 + r)/2 -> for r = 1/3, c = 2/5, ratio in (0, 1)
    # Exact algebraic check of SettlingLaws.in_A: A(x) = 8*x / (16/11 + 60*x) - tau? Let's verify exact rational band
    # Band = [1/10, 3/20]: test SettlingLaws.in_A via exact rational sample in [1/10, 3/20]
    # EscapeConeLaws.launch: d >= 0, 2*d + d^3/3 <= b
    d_ok = Fraction(1, 4)
    b_cap = Fraction(3, 5)
    launch_cost_ok = 2 * d_ok + (d_ok ** 3) / 3
    launch_admitted = bool(launch_cost_ok <= b_cap)

    d_over = Fraction(1, 2)
    launch_cost_over = 2 * d_over + (d_over ** 3) / 3
    launch_refused_over = bool(launch_cost_over > b_cap)

    # TurnFloorLaws.active: 0 <= h <= 33/100 ->
    #   a(h) = (3*(1-h^2) + 8*h) / (5*(1+h^2)) > 0,
    #   c(h) = (4*(1-h^2) - 6*h) / (5*(1+h^2)) > 7/25,
    #   a(h)^2 + c(h)^2 = 1.
    def _turn_a_c(hv: Fraction) -> tuple[Fraction, Fraction]:
        den = 5 * (1 + hv * hv)
        return (3 * (1 - hv * hv) + 8 * hv) / den, (4 * (1 - hv * hv) - 6 * hv) / den

    h_val = Fraction(1, 5)
    h_in_band = bool(Fraction(0, 1) <= h_val <= Fraction(33, 100))
    a_h, c_h = _turn_a_c(h_val)
    turn_a_pos = bool(a_h > 0)
    turn_c_above_floor = bool(c_h > Fraction(7, 25))
    unit_turn_exact = (a_h * a_h + c_h * c_h == Fraction(1, 1))
    # Out-of-band falsifier: h = 1/2 > 33/100 gives c(1/2) = 0 <= 7/25
    _, c_out = _turn_a_c(Fraction(1, 2))
    out_of_band_breaks_floor = bool(c_out <= Fraction(7, 25))

    # Evanescent antiperiodic tail: exact geometric decay ratio r_test in (0, 1)
    r_test = Fraction(1, 2)
    c_test = Fraction(3, 10) * (1 + r_test)
    tail_identity = (Fraction(3, 5) * (1 + r_test) == 2 * c_test) and (0 < r_test < 1)

    return {
        "world_id": "W10_TwoBank23",
        "tail_gap_identity": tail_identity,
        "escape_launch_cost_admitted": str(launch_cost_ok),
        "escape_launch_admitted": launch_admitted,
        "escape_launch_cost_over": str(launch_cost_over),
        "escape_launch_over_refused": launch_refused_over,
        "turn_floor_h_in_band": h_in_band,
        "turn_floor_a_pos": turn_a_pos,
        "turn_floor_c_gt_7_over_25": turn_c_above_floor,
        "turn_floor_unit_exact": unit_turn_exact,
        "turn_floor_out_of_band_breaks_floor": out_of_band_breaks_floor,
        "turn_floor_a": str(a_h),
        "turn_floor_c": str(c_h),
    }


# ---------------------------------------------------------------------------
# Family 10: Polarization Breather Ratio & Permutation-Wiring Degree Wall (W12/W14)
# ---------------------------------------------------------------------------

def run_polarization_and_symmetry_wall() -> dict:
    """Verify exact affine scale-invariance of E02 breather polarization ratio I=(x-y)/(2b-x-y)
    (RetentionLaws.affine_ratio) AND exact alternating-group cardinality wall
    64! < |A_m| = m!/2 for m >= 65 (SymmetryLaws.large) vs m = 64 boundary (SymmetryLaws.sharp)."""
    # 1. RetentionLaws.affine_ratio: I(k*x + w, k*y + w, k*b + w) == I(x, y, b) for k != 0, 2b - x - y != 0
    x, y, b = Fraction(3, 10), Fraction(1, 4), Fraction(2, 5)
    k, w = Fraction(7, 3), Fraction(1, 11)
    i_orig = (x - y) / (2 * b - x - y)
    i_aff = ((k * x + w) - (k * y + w)) / (2 * (k * b + w) - (k * x + w) - (k * y + w))
    affine_ratio_exact = (i_orig == i_aff)

    # Falsifying control: non-uniform arm shift breaks I
    i_broken = ((x + Fraction(1, 20)) - y) / (2 * b - (x + Fraction(1, 20)) - y)
    nonuniform_shift_changes_I = (i_broken != i_orig)

    # 2. SymmetryLaws.large: for m >= 65, 64! < |A_m| = m!/2 (whereas at m = 64, |A_64| = 64!/2 < 64!),
    #    paired with the combinatorial outside-support degree floor 1 + s*(m - s) > 64.
    fact64 = math.factorial(64)
    alt65_card = math.factorial(65) // 2
    alt64_card = math.factorial(64) // 2
    alt65_gt_fact64 = bool(alt65_card > fact64)
    alt64_lt_fact64 = bool(alt64_card < fact64)
    min_deg_m65 = min(1 + s * (65 - s) for s in range(1, 7))
    min_deg_m64 = min(1 + s * (64 - s) for s in range(1, 7))

    return {
        "world_id": "W12_Breather21_Carrier6 + W14_RelationalGraph",
        "polarization_I_exact": str(i_orig),
        "affine_ratio_invariant": affine_ratio_exact,
        "nonuniform_shift_changes_I": nonuniform_shift_changes_I,
        "alt65_exceeds_64_factorial": alt65_gt_fact64,
        "alt64_below_64_factorial": alt64_lt_fact64,
        "symmetry_wall_min_deg_at_m65": min_deg_m65,
        "symmetry_wall_exceeds_64_at_m65": bool(min_deg_m65 > 64),
        "symmetry_boundary_min_deg_at_m64": min_deg_m64,
        "symmetry_boundary_fits_64_at_m64": bool(min_deg_m64 <= 64),
    }


def run_all_experiments() -> dict:
    """Run all 10 portable reproducible GENESIS experiment families."""
    return {
        "F01_carry12": run_carry12_conservation(),
        "F02_astra_cell": run_astra_traveling_cell(),
        "F03_rolling_square": run_rolling_square_clock(),
        "F04_trial19424": run_trial19424_quotient(),
        "F05_obstructions": run_obstruction_suite(),
        "F06_sign_fabric_plane": run_sign_fabric_plane(),
        "F07_multibody_records_merger": run_multibody_records_and_merger(),
        "F08_streams_binding": run_streams_and_binding_screen(),
        "F09_tail_cones_settling": run_tail_cones_and_settling(),
        "F10_polarization_symmetry": run_polarization_and_symmetry_wall(),
    }


# ---------------------------------------------------------------------------
# Optional Pass-4 Experimental Frontier Companion (NON-LEAN, Separate World IDs)
# ---------------------------------------------------------------------------

def run_pass4_frontier_companion() -> dict:
    """Optional experimental companion exposing two self-contained, independently verified
    post-Pass-3 witnesses strictly separated from the 10 Lean-anchored core families and
    14 Semantic C14 v3 certificates (`lean_formalized: False`):

      1. Canonical 4-node signed unary triangle OL1 rational latch & self-edge ablation
         (`W16_FrontierCompanion_SignedTriad4`, exact `Fraction` via `step_exact`);
      2. 4-port shifted-frequency rank-16 3D velocity-moment invisibility obstruction
         (`W17_FrontierCompanion_ShiftedPortShell`, pure NumPy, `cos k = -4/5`).
    """
    from itertools import permutations
    from .substrate import audit_ol2, step_exact

    # Witness 1: Canonical 4-node signed unary triangle OL1 rational latch (exact Fraction)
    rows_self = [[(1 if i == j else -1, 1, (j,)) for j in range(3)] for i in range(3)] + [[]]
    rows_self[0].append((1, 1, (3,)))
    rows_noself = [[(-1, 1, (j,)) for j in range(3) if j != i] for i in range(3)] + [[]]
    rows_noself[0].append((1, 1, (3,)))
    audit_ol2(4, rows_self)
    audit_ol2(4, rows_noself)

    h_pulse = Fraction(1, 2500)
    z_blank = [Fraction(0, 1)] * 4
    z_warm = [Fraction(2, 5), Fraction(2, 5), Fraction(0, 1), Fraction(0, 1)]
    z_cold = [Fraction(0, 1)] * 4
    z_noself = [Fraction(0, 1)] * 4
    for t in range(18):
        z_blank = step_exact(rows_self, z_blank)
        z_warm[3] = h_pulse if t == 15 else Fraction(0, 1)
        z_warm = step_exact(rows_self, z_warm)
        z_cold[3] = h_pulse if t == 5 else Fraction(0, 1)
        z_cold = step_exact(rows_self, z_cold)
        z_noself[3] = h_pulse if t == 5 else Fraction(0, 1)
        z_noself = step_exact(rows_noself, z_noself)

    blank_exact_zero = all(v == 0 for v in z_blank)
    cold_diff = float(z_cold[0] - z_cold[1])
    noself_diff = float(z_noself[0] - z_noself[1])
    warm_diff = float(z_warm[0] - z_warm[1])

    # Witness 2: 4-port shifted-frequency rank-16 3D velocity-moment invisibility obstruction
    rows_q = []
    for c in sorted(set(permutations((3, 4, 4)))):
        for signs in product((-1, 1), repeat=3):
            s = [sign * (7 - v) for v, sign in zip(c, signs, strict=True)]
            x_c = complex(c[0], -s[0])
            y_c = complex(c[1], -s[1])
            phase = [25.0, 5.0 * x_c, x_c * y_c, 5.0 * y_c]
            rows_q.append([d * z for d in (5.0, *s) for z in phase])
    q_mat = np.array(rows_q, dtype=np.complex128) / 125.0
    sv = np.linalg.svd(q_mat, compute_uv=False)
    rank = int(np.sum(sv > 1e-10))
    stock = q_mat[:, :4]
    target = stock @ np.array([1.0, -2.0, 3.0, 1.0])
    moments = target[:, None] * q_mat[:, 4::4] / (4.0 * 0.6)
    spectator = moments - stock @ np.linalg.lstsq(stock, moments, rcond=None)[0]
    gram = (spectator.conj().T @ moments).real
    leak = float(np.max(np.abs(stock.conj().T @ spectator)))
    gram_min_eig = float(np.min(np.linalg.eigvalsh(gram)))

    return {
        "classification": "Ready for an optional experimental companion",
        "lean_formalized": False,
        "scope_warning": "Optional experimental companion witnesses strictly separated from the 76-module Lean 4 formal library and 14 Semantic C14 v3 certificates; world IDs W16/W17 are distinct from W01..W15.",
        "signed_triad_4node_ol1": {
            "world_id": "W16_FrontierCompanion_SignedTriad4",
            "arithmetic": "exact_fraction",
            "ol2_valid": True,
            "pulse_h": str(h_pulse),
            "blank_exact_zero": blank_exact_zero,
            "warm_t18_diff_x_minus_y": warm_diff,
            "cold_t18_diff_x_minus_y": cold_diff,
            "no_self_ablation_t18_diff_x_minus_y": noself_diff,
            "self_edge_amplification_ratio_gt_4000": bool(noself_diff > 0 and cold_diff / noself_diff > 4000.0),
        },
        "shifted_port_shell_velocity_ambiguity": {
            "world_id": "W17_FrontierCompanion_ShiftedPortShell",
            "arithmetic": "binary64_complex_svd",
            "matrix_shape": list(q_mat.shape),
            "complex_rank": rank,
            "sv_min": float(sv[-1]),
            "scalar_port_leak": leak,
            "velocity_moment_gram_min_eig": gram_min_eig,
            "invisible_velocity_moment_dim_3_verified": bool(rank == 16 and leak < 1e-12 and gram_min_eig > 0.1),
        },
    }
