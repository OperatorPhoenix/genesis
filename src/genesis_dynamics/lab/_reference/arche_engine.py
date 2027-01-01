"""relic/docs/working/geodesic_campaign/harness/arche_engine.py -- Canonical ARCHĒ One-Law Hypergraph Engine & Constraint Auditor.

Implements the exact canonical ARCHĒ / One-Law saturating hypergraph dynamics:
    z_i(t+1) = shrink_tau( (u_i(t) + g * S_i(z(t))) / (g_L + |u_i(t)| + g * D_i(z(t))) )
where:
    S_i(z) = sum_{e in in(i)} s_e * m_e * prod_{j in e} z_j
    D_i(z) = sum_{e in in(i)} m_e * |prod_{j in e} z_j|
    shrink_tau(y) = y - tau if y > tau, y + tau if y < -tau, else 0.

Canonical single-species constants (matching `tools/atlas_tools/theia/schema.py`):
    g = 11/32, g_L = 1/2, tau = 2^-20,
    u_i(t) = 0 for all t > 0 (autonomous),
    s_e in {-1, 0, +1}, integer 1 <= m_e <= 8, arity 1 <= k <= 3, deg_in <= 64,
    OL2 distinct-tuple / coalesced multiplicity cap (sum m_e <= 8 per canonical sorted factor tuple).

Strictly CPU-only, pure stdlib + NumPy, zero imports from `platform/`, and `-B -O`-safe (zero bare `assert`s).
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
from typing import Any, Mapping, Sequence

import numpy as np

# ---------------------------------------------------------------------------
# Canonical ARCHĒ Constants (matching `tools/atlas_tools/theia/schema.py`)
# ---------------------------------------------------------------------------

G_EXACT: Fraction = Fraction(11, 32)
GL_EXACT: Fraction = Fraction(1, 2)
TAU_EXACT: Fraction = Fraction(1, 1 << 20)

CANONICAL_M_MAX: int = 8
CANONICAL_K_MAX: int = 3
CANONICAL_DEG_IN_MAX: int = 64

F32 = np.float32
G_F32: np.float32 = F32(11.0 / 32.0)
GL_F32: np.float32 = F32(0.5)
TAU_F32: np.float32 = F32(1.0 / 1048576.0)

# Binary-compatible 16-byte packed hyperedge dtype (`tools/atlas_tools/theia/schema.py:ONE_LAW_EDGE16_DTYPE`)
ONE_LAW_EDGE16_DTYPE = np.dtype(
    [("j0", "<i4"), ("j1", "<i4"), ("j2", "<i4"), ("meta", "<u4")],
    align=True,
)


class GeodesicConstraintError(RuntimeError):
    """Fail-closed refusal raised on any Section I physical constraint or schema violation."""


def check_invariant(cond: bool, code: str, detail: str) -> None:
    """`-O`-safe invariant check (never stripped by `python -O`)."""
    if not cond:
        raise GeodesicConstraintError(f"GEODESIC[{code}]: {detail}")


def _to_fraction(val: Fraction | int | float | str) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, (float, np.floating)):
        return Fraction(float(val))
    raise GeodesicConstraintError(f"GEODESIC[BAD-FRAC]: Cannot convert {val!r} ({type(val).__name__}) to Fraction")


def encode_edge_meta(sign: int, mult: int) -> np.uint32:
    check_invariant(sign in (-1, 0, 1), "BAD-SIGN", f"Hyperedge sign must be in {{-1, 0, +1}}, got {sign}")
    check_invariant(
        isinstance(mult, (int, np.integer)) and not isinstance(mult, bool) and 1 <= int(mult) <= 0x0FFFFFFF,
        "BAD-MULT",
        f"Hyperedge integer mult must be in 1..{0x0FFFFFFF}, got {mult!r}",
    )
    return np.uint32(((int(mult) & 0x0FFFFFFF) << 4) | ((int(sign) + 1) & 0xF))


def decode_edge_meta(meta: int | np.uint32) -> tuple[int, int]:
    m_int = int(meta)
    sign = (m_int & 0xF) - 1
    mult = m_int >> 4
    return sign, mult


def edge_factors(edges: np.ndarray, e_idx: int) -> tuple[int, ...]:
    j0 = int(edges["j0"][e_idx])
    j1 = int(edges["j1"][e_idx])
    j2 = int(edges["j2"][e_idx])
    if j1 < 0:
        return (j0,)
    if j2 < 0:
        return (j0, j1)
    return (j0, j1, j2)


def array_sha256(arr: np.ndarray) -> str:
    view = np.ascontiguousarray(arr)
    h = hashlib.sha256()
    h.update(f"{view.dtype.str}:{view.shape}:".encode("utf-8"))
    h.update(view.tobytes())
    return h.hexdigest()


# ---------------------------------------------------------------------------
# ArcheConfig: Canonical vs Explicitly Tagged Relaxed Mode
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ArcheConfig:
    """Immutable configuration for ARCHĒ dynamics.

    Default is strict `track="canonical"` (single-species canonical ARCHĒ constants).
    Any departure from canonical single-species constants requires `track="relaxed"` and
    automatically records every assumption delta in `relaxed_assumptions`.
    """

    track: str = "canonical"
    g: Fraction = G_EXACT
    g_l: Fraction = GL_EXACT
    tau: Fraction = TAU_EXACT
    m_max: int = CANONICAL_M_MAX
    k_max: int = CANONICAL_K_MAX
    deg_in_max: int = CANONICAL_DEG_IN_MAX
    enforce_ol2: bool = True
    n_species: int = 1
    extra_relaxed_notes: tuple[str, ...] = ()
    relaxed_assumptions: tuple[str, ...] = field(init=False)

    def __post_init__(self) -> None:
        g_frac = _to_fraction(self.g)
        gl_frac = _to_fraction(self.g_l)
        tau_frac = _to_fraction(self.tau)
        object.__setattr__(self, "g", g_frac)
        object.__setattr__(self, "g_l", gl_frac)
        object.__setattr__(self, "tau", tau_frac)

        check_invariant(self.track in ("canonical", "relaxed"), "BAD-TRACK", f"Invalid track={self.track!r}")
        check_invariant(g_frac >= 0, "BAD-G", f"g must be >= 0, got {g_frac}")
        check_invariant(gl_frac > 0, "BAD-GL", f"g_l must be > 0, got {gl_frac}")
        check_invariant(tau_frac >= 0, "BAD-TAU", f"tau must be >= 0, got {tau_frac}")
        check_invariant(self.m_max >= 1, "BAD-MMAX", f"m_max must be >= 1, got {self.m_max}")
        check_invariant(1 <= self.k_max <= 3, "BAD-KMAX", f"Packed Edge16 requires 1 <= k_max <= 3, got {self.k_max}")
        check_invariant(self.deg_in_max >= 1, "BAD-DEGMAX", f"deg_in_max must be >= 1, got {self.deg_in_max}")
        check_invariant(self.n_species >= 1, "BAD-SPECIES", f"n_species must be >= 1, got {self.n_species}")

        deltas: list[str] = []
        if g_frac != G_EXACT:
            deltas.append(f"g={g_frac} (canonical={G_EXACT})")
        if gl_frac != GL_EXACT:
            deltas.append(f"g_l={gl_frac} (canonical={GL_EXACT})")
        if tau_frac != TAU_EXACT:
            deltas.append(f"tau={tau_frac} (canonical={TAU_EXACT})")
        if self.m_max != CANONICAL_M_MAX:
            deltas.append(f"m_max={self.m_max} (canonical={CANONICAL_M_MAX})")
        if self.k_max != CANONICAL_K_MAX:
            deltas.append(f"k_max={self.k_max} (canonical={CANONICAL_K_MAX})")
        if self.deg_in_max != CANONICAL_DEG_IN_MAX:
            deltas.append(f"deg_in_max={self.deg_in_max} (canonical={CANONICAL_DEG_IN_MAX})")
        if not self.enforce_ol2:
            deltas.append("enforce_ol2=False (canonical=True)")
        if self.n_species != 1:
            deltas.append(f"n_species={self.n_species} (canonical=1)")
        for note in self.extra_relaxed_notes:
            s_note = str(note).strip()
            if s_note and s_note not in deltas:
                deltas.append(s_note)

        if self.track == "canonical":
            check_invariant(
                len(deltas) == 0,
                "CANONICAL-VIOLATION",
                f"track='canonical' cannot depart from canonical single-species ARCHĒ: {deltas}",
            )
        else:
            if len(deltas) == 0:
                deltas.append("explicit_relaxed_track_without_constant_delta")

        object.__setattr__(self, "relaxed_assumptions", tuple(deltas))

    @classmethod
    def canonical(cls) -> ArcheConfig:
        return cls(track="canonical")

    @classmethod
    def relaxed(
        cls,
        *,
        g: Fraction | int | float | str = G_EXACT,
        g_l: Fraction | int | float | str = GL_EXACT,
        tau: Fraction | int | float | str = TAU_EXACT,
        m_max: int = CANONICAL_M_MAX,
        k_max: int = CANONICAL_K_MAX,
        deg_in_max: int = CANONICAL_DEG_IN_MAX,
        enforce_ol2: bool = True,
        n_species: int = 1,
        extra_notes: Sequence[str] = (),
    ) -> ArcheConfig:
        return cls(
            track="relaxed",
            g=_to_fraction(g),
            g_l=_to_fraction(g_l),
            tau=_to_fraction(tau),
            m_max=int(m_max),
            k_max=int(k_max),
            deg_in_max=int(deg_in_max),
            enforce_ol2=bool(enforce_ol2),
            n_species=int(n_species),
            extra_relaxed_notes=tuple(str(x) for x in extra_notes),
        )

    @property
    def has_canonical_constants_only(self) -> bool:
        """True iff (g, g_l, tau, m_max, k_max, deg_in_max, enforce_ol2) are all canonical (even if n_species > 1)."""
        return (
            self.g == G_EXACT
            and self.g_l == GL_EXACT
            and self.tau == TAU_EXACT
            and self.m_max == CANONICAL_M_MAX
            and self.k_max == CANONICAL_K_MAX
            and self.deg_in_max == CANONICAL_DEG_IN_MAX
            and self.enforce_ol2
        )

    @property
    def g_f64(self) -> float:
        return float(self.g)

    @property
    def gl_f64(self) -> float:
        return float(self.g_l)

    @property
    def tau_f64(self) -> float:
        return float(self.tau)

    @property
    def g_f32(self) -> np.float32:
        return G_F32 if self.g == G_EXACT else F32(float(self.g))

    @property
    def gl_f32(self) -> np.float32:
        return GL_F32 if self.g_l == GL_EXACT else F32(float(self.g_l))

    @property
    def tau_f32(self) -> np.float32:
        return TAU_F32 if self.tau == TAU_EXACT else F32(float(self.tau))

    def to_dict(self) -> dict[str, Any]:
        return {
            "track": self.track,
            "g": f"{self.g.numerator}/{self.g.denominator}",
            "g_l": f"{self.g_l.numerator}/{self.g_l.denominator}",
            "tau": f"{self.tau.numerator}/{self.tau.denominator}",
            "m_max": self.m_max,
            "k_max": self.k_max,
            "deg_in_max": self.deg_in_max,
            "enforce_ol2": self.enforce_ol2,
            "n_species": self.n_species,
            "relaxed_assumptions": list(self.relaxed_assumptions),
        }

    def config_hash(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":")).encode("utf-8")
        return hashlib.sha256(payload).hexdigest()


# ---------------------------------------------------------------------------
# Static Immutable Pure-Integer Hypergraph CSR (`ArcheCSR`)
# ---------------------------------------------------------------------------


def _compute_csr_sha256(n_coords: int, row_off: np.ndarray, edges: np.ndarray) -> str:
    h = hashlib.sha256()
    h.update(f"n={int(n_coords)}:".encode("utf-8"))
    h.update(array_sha256(row_off).encode("utf-8"))
    h.update(b":")
    h.update(array_sha256(edges).encode("utf-8"))
    return h.hexdigest()


@dataclass(frozen=True)
class ArcheCSR:
    """Immutable static pure-integer hypergraph CSR, duck-type compatible with `theia.schema.OneLawCSR`.

    Arrays `row_off` and `edges` are locked read-only (`flags.writeable = False`) at construction
    and fingerprinted with SHA-256 to guarantee zero post-init weight mutation.
    """

    name: str
    n_coords: int
    row_off: np.ndarray
    edges: np.ndarray
    config: ArcheConfig = field(default_factory=ArcheConfig.canonical)
    sens_idx: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.int32))
    mot_idx: np.ndarray = field(default_factory=lambda: np.zeros(0, dtype=np.int32))
    metadata: dict[str, Any] = field(default_factory=dict)
    csr_sha256: str = field(init=False)

    def __post_init__(self) -> None:
        n = int(self.n_coords)
        check_invariant(n >= 1, "N-COORDS", f"n_coords must be >= 1, got {n}")
        roff = np.array(self.row_off, dtype=np.int32, copy=True)
        eds = np.array(self.edges, dtype=ONE_LAW_EDGE16_DTYPE, copy=True)
        s_idx = np.array(self.sens_idx, dtype=np.int32, copy=True)
        m_idx = np.array(self.mot_idx, dtype=np.int32, copy=True)
        check_invariant(roff.shape == (n + 1,), "CSR-SHAPE", f"row_off shape {roff.shape} != ({n + 1},)")
        check_invariant(
            int(roff[0]) == 0 and int(roff[-1]) == int(eds.shape[0]),
            "CSR-BOUNDS",
            f"Invalid row_off endpoints: row_off[0]={int(roff[0])}, row_off[-1]={int(roff[-1])}, n_edges={int(eds.shape[0])}",
        )
        roff.flags.writeable = False
        eds.flags.writeable = False
        s_idx.flags.writeable = False
        m_idx.flags.writeable = False

        object.__setattr__(self, "n_coords", n)
        object.__setattr__(self, "row_off", roff)
        object.__setattr__(self, "edges", eds)
        object.__setattr__(self, "sens_idx", s_idx)
        object.__setattr__(self, "mot_idx", m_idx)
        object.__setattr__(self, "metadata", dict(self.metadata))
        object.__setattr__(self, "csr_sha256", _compute_csr_sha256(n, roff, eds))

    @property
    def n_edges(self) -> int:
        return int(self.edges.shape[0])

    def verify_unmutated(self) -> None:
        check_invariant(
            (not self.row_off.flags.writeable) and (not self.edges.flags.writeable),
            "CSR-MUTABLE",
            "CSR buffers are writeable; static weight immutability violated",
        )
        cur = _compute_csr_sha256(self.n_coords, self.row_off, self.edges)
        check_invariant(
            cur == self.csr_sha256,
            "CSR-MUTATED",
            f"CSR hash changed after initialization ({self.csr_sha256[:12]} != {cur[:12]})",
        )

    def incoming_terms_exact(self) -> list[list[tuple[int, int, tuple[int, ...]]]]:
        """Unpack CSR into per-coordinate lists of `(sign, mult, factors)`."""
        out: list[list[tuple[int, int, tuple[int, ...]]]] = []
        for i in range(self.n_coords):
            row: list[tuple[int, int, tuple[int, ...]]] = []
            for e in range(int(self.row_off[i]), int(self.row_off[i + 1])):
                sg, mult = decode_edge_meta(self.edges["meta"][e])
                row.append((sg, mult, edge_factors(self.edges, e)))
            out.append(row)
        return out


def compile_incoming_to_csr(
    n_coords: int,
    incoming: Sequence[Sequence[tuple[int, int, Sequence[int]]]] | Mapping[int, Sequence[tuple[int, int, Sequence[int]]]],
    *,
    config: ArcheConfig | None = None,
    name: str = "arche_csr",
    metadata: Mapping[str, Any] | None = None,
) -> ArcheCSR:
    """Compile per-coordinate incoming hyperedges `(sign, mult, factors)` into an immutable `ArcheCSR`."""
    cfg = ArcheConfig.canonical() if config is None else config
    n = int(n_coords)
    check_invariant(n >= 1, "N-COORDS", f"n_coords must be >= 1, got {n}")
    row_off = np.zeros(n + 1, dtype=np.int32)
    edge_rows: list[tuple[int, int, int, int]] = []
    is_map = isinstance(incoming, Mapping)
    if not is_map:
        check_invariant(len(incoming) == n, "INCOMING-LEN", f"len(incoming)={len(incoming)} != n_coords={n}")

    for i in range(n):
        terms = incoming.get(i, ()) if is_map else incoming[i]
        for raw_t in terms:
            check_invariant(len(raw_t) == 3, "TERM-TUPLE", f"Term must be (sign, mult, factors), got {raw_t!r}")
            sg, mult, facs_seq = raw_t
            facs = [int(x) for x in facs_seq]
            check_invariant(
                1 <= len(facs) <= 3,
                "EDGE-ORDER",
                f"Arity k={len(facs)} outside 1..3 at coord {i}",
            )
            for jf in facs:
                check_invariant(0 <= jf < n, "FACTOR-RANGE", f"Factor {jf} outside 0..{n - 1} at coord {i}")
            j0 = facs[0]
            j1 = facs[1] if len(facs) >= 2 else -1
            j2 = facs[2] if len(facs) == 3 else -1
            edge_rows.append((j0, j1, j2, int(encode_edge_meta(int(sg), int(mult)))))
        row_off[i + 1] = len(edge_rows)

    edges = np.zeros(len(edge_rows), dtype=ONE_LAW_EDGE16_DTYPE)
    for idx, (j0, j1, j2, meta) in enumerate(edge_rows):
        edges[idx]["j0"] = j0
        edges[idx]["j1"] = j1
        edges[idx]["j2"] = j2
        edges[idx]["meta"] = np.uint32(meta)

    return ArcheCSR(
        name=name,
        n_coords=n,
        row_off=row_off,
        edges=edges,
        config=cfg,
        metadata=dict(metadata) if metadata is not None else {},
    )


# ---------------------------------------------------------------------------
# Homogeneous Lattice & General Hypergraph Specifications
# ---------------------------------------------------------------------------


def _reflect_index(idx: int, length: int) -> int:
    """Half-cell mirror reflection onto `[0, length)` preserving exact reflection symmetry `x -> L-1-x`."""
    if length == 1:
        return 0
    k = int(idx)
    while k < 0 or k >= length:
        if k < 0:
            k = -1 - k
        if k >= length:
            k = 2 * length - 1 - k
    return k


@dataclass(frozen=True)
class StencilTerm:
    """One spatially invariant hyperedge term in a homogeneous lattice unit-cell rule.

    `offsets`: tuple of spatial offset tuples, one per factor (`1 <= len(offsets) <= 3`).
        For 1D lattices, integer offsets like `(-1, 1)` or `(0,)` are normalized automatically
        to `((-1,), (1,))` and `((0,),)`.
    `dst_species`: target species index inside the unit cell (`0 <= dst_species < n_species`).
    `src_species`: source species index per factor (defaults to all `0` for single-species).
    """

    sign: int
    mult: int
    offsets: tuple[tuple[int, ...], ...]
    dst_species: int = 0
    src_species: tuple[int, ...] | None = None

    def __post_init__(self) -> None:
        check_invariant(self.sign in (-1, 0, 1), "STENCIL-SIGN", f"Invalid sign {self.sign}")
        check_invariant(
            isinstance(self.mult, (int, np.integer)) and not isinstance(self.mult, bool) and int(self.mult) >= 1,
            "STENCIL-MULT",
            f"Invalid integer mult {self.mult!r}",
        )
        raw_offs = self.offsets
        check_invariant(len(raw_offs) >= 1, "STENCIL-EMPTY", "offsets must be non-empty")
        norm_offs: list[tuple[int, ...]] = []
        for off in raw_offs:
            if isinstance(off, (int, np.integer)) and not isinstance(off, bool):
                norm_offs.append((int(off),))
            else:
                norm_offs.append(tuple(int(c) for c in off))
        ndim = len(norm_offs[0])
        for o in norm_offs:
            check_invariant(len(o) == ndim, "STENCIL-NDIM", f"Inconsistent offset dimensions in {norm_offs}")
        k = len(norm_offs)
        check_invariant(1 <= k <= 3, "STENCIL-ARITY", f"Arity k={k} outside 1..3")

        if self.src_species is None:
            src_sp = tuple(0 for _ in range(k))
        else:
            src_sp = tuple(int(s) for s in self.src_species)
            check_invariant(len(src_sp) == k, "STENCIL-SRC-SP", f"len(src_species)={len(src_sp)} != arity {k}")

        object.__setattr__(self, "sign", int(self.sign))
        object.__setattr__(self, "mult", int(self.mult))
        object.__setattr__(self, "offsets", tuple(norm_offs))
        object.__setattr__(self, "dst_species", int(self.dst_species))
        object.__setattr__(self, "src_species", src_sp)


@dataclass(frozen=True)
class HomogeneousLatticeSpec:
    """Spatially homogeneous 1D/2D/3D lattice specification compiling to an identical local rule at every site.

    Supports periodic (ring/torus), open (zero exterior), and reflecting boundaries, plus both
    single-species (`n_species=1`, canonical track) and explicitly tagged multi-species unit-cell
    lattices (`n_species > 1`, must pass `ArcheConfig.relaxed(n_species=...)`).
    """

    shape: tuple[int, ...]
    terms: tuple[StencilTerm, ...]
    boundary: str = "periodic"
    n_species: int = 1
    config: ArcheConfig | None = None
    name: str = "homogeneous_lattice"
    coalesce_boundary_folds: bool = True

    def __post_init__(self) -> None:
        shp = tuple(int(s) for s in self.shape)
        check_invariant(1 <= len(shp) <= 3, "LATTICE-NDIM", f"Supported lattice dimensions are 1..3, got {shp}")
        for s in shp:
            check_invariant(s >= 1, "LATTICE-SIZE", f"Lattice axis size must be >= 1, got {shp}")
        check_invariant(
            self.boundary in ("periodic", "open", "reflecting"),
            "LATTICE-BC",
            f"Unsupported boundary={self.boundary!r}",
        )
        n_sp = int(self.n_species)
        check_invariant(n_sp >= 1, "LATTICE-SPECIES", f"n_species must be >= 1, got {n_sp}")

        norm_terms = tuple(
            t if isinstance(t, StencilTerm) else StencilTerm(*t)
            for t in self.terms
        )
        ndim = len(shp)
        for t in norm_terms:
            check_invariant(
                len(t.offsets[0]) == ndim,
                "STENCIL-DIM-MISMATCH",
                f"Term offset dim {len(t.offsets[0])} != lattice dim {ndim}",
            )
            check_invariant(
                0 <= t.dst_species < n_sp,
                "STENCIL-DST-SP",
                f"dst_species={t.dst_species} outside 0..{n_sp - 1}",
            )
            check_invariant(t.src_species is not None, "STENCIL-SRC-NONE", "src_species missing")
            for sp in t.src_species:  # type: ignore[union-attr]
                check_invariant(0 <= sp < n_sp, "STENCIL-SRC-SP", f"src_species={sp} outside 0..{n_sp - 1}")

        if self.config is None:
            if n_sp == 1:
                cfg = ArcheConfig.canonical()
            else:
                raise GeodesicConstraintError(
                    "GEODESIC[SPECIES-EXPLICIT-RELAXED]: Multi-species lattice (n_species > 1) must explicitly "
                    f"supply ArcheConfig.relaxed(n_species={n_sp}) so the relaxation is logged."
                )
        else:
            cfg = self.config
            check_invariant(
                cfg.n_species == n_sp,
                "CONFIG-SPECIES-MISMATCH",
                f"config.n_species={cfg.n_species} != spec.n_species={n_sp}",
            )

        object.__setattr__(self, "shape", shp)
        object.__setattr__(self, "terms", norm_terms)
        object.__setattr__(self, "n_species", n_sp)
        object.__setattr__(self, "config", cfg)

    @property
    def ndim(self) -> int:
        return len(self.shape)

    @property
    def n_sites(self) -> int:
        acc = 1
        for s in self.shape:
            acc *= s
        return acc

    @property
    def n_coords(self) -> int:
        return self.n_sites * self.n_species

    @property
    def max_radius(self) -> int:
        r = 0
        for t in self.terms:
            for off in t.offsets:
                for c in off:
                    if abs(c) > r:
                        r = abs(c)
        return r

    def site_to_linear(self, site: tuple[int, ...]) -> int:
        idx = 0
        for s_val, dim in zip(site, self.shape):
            idx = idx * dim + s_val
        return idx

    def coord_index(self, site: tuple[int, ...], species: int = 0) -> int:
        return self.site_to_linear(site) * self.n_species + int(species)

    def is_reflection_symmetric(self, axis: int | None = None) -> bool:
        """Check whether the local stencil multiset is invariant under spatial reflection."""
        axes = tuple(range(self.ndim)) if axis is None else (int(axis),)
        for ax in axes:
            orig: dict[int, list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]] = defaultdict(list)
            refl: dict[int, list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]] = defaultdict(list)
            for t in self.terms:
                assert_src = t.src_species if t.src_species is not None else (0,) * len(t.offsets)
                key_o = tuple(sorted((off, sp) for off, sp in zip(t.offsets, assert_src)))
                key_r = tuple(
                    sorted(
                        (
                            tuple(-c if d == ax else c for d, c in enumerate(off)),
                            sp,
                        )
                        for off, sp in zip(t.offsets, assert_src)
                    )
                )
                orig[t.dst_species].append((t.sign, t.mult, key_o))
                refl[t.dst_species].append((t.sign, t.mult, key_r))
            for sp in range(self.n_species):
                if sorted(orig[sp]) != sorted(refl[sp]):
                    return False
        return True

    def is_d4_isotropic(self) -> bool:
        """For 2D lattices, check full D4 isotropy (both axis reflections AND 90-degree rotation)."""
        if self.ndim != 2:
            return self.is_reflection_symmetric()
        if not self.is_reflection_symmetric():
            return False
        orig: dict[int, list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]] = defaultdict(list)
        rot90: dict[int, list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]] = defaultdict(list)
        for t in self.terms:
            src_sp = t.src_species if t.src_species is not None else (0,) * len(t.offsets)
            key_o = tuple(sorted((off, sp) for off, sp in zip(t.offsets, src_sp)))
            key_r = tuple(sorted(((-off[1], off[0]), sp) for off, sp in zip(t.offsets, src_sp)))
            orig[t.dst_species].append((t.sign, t.mult, key_o))
            rot90[t.dst_species].append((t.sign, t.mult, key_r))
        for sp in range(self.n_species):
            if sorted(orig[sp]) != sorted(rot90[sp]):
                return False
        return True

    def compile(self) -> ArcheCSR:
        """Compile the homogeneous lattice rule into an immutable static `ArcheCSR`."""
        n = self.n_coords
        incoming: list[list[tuple[int, int, tuple[int, ...]]]] = [[] for _ in range(n)]

        # Group stencil terms by destination species preserving exact declaration order
        terms_by_sp: list[list[StencilTerm]] = [[] for _ in range(self.n_species)]
        for t in self.terms:
            terms_by_sp[t.dst_species].append(t)

        # Enumerate all lattice sites in row-major order
        for site_idx in range(self.n_sites):
            # Unravel site_idx
            rem = site_idx
            coords_rev: list[int] = []
            for dim in reversed(self.shape):
                coords_rev.append(rem % dim)
                rem //= dim
            site = tuple(reversed(coords_rev))

            for dst_sp in range(self.n_species):
                dst_coord = site_idx * self.n_species + dst_sp
                row_terms: list[tuple[int, int, tuple[int, ...]]] = []
                for t in terms_by_sp[dst_sp]:
                    src_sps = t.src_species if t.src_species is not None else (0,) * len(t.offsets)
                    fac_coords: list[int] = []
                    oob = False
                    for off, src_sp in zip(t.offsets, src_sps):
                        nb_site: list[int] = []
                        for x_c, dx, dim in zip(site, off, self.shape):
                            nx = x_c + dx
                            if self.boundary == "periodic":
                                nx = nx % dim
                            elif self.boundary == "open":
                                if nx < 0 or nx >= dim:
                                    oob = True
                                    break
                            else:  # reflecting
                                nx = _reflect_index(nx, dim)
                            nb_site.append(nx)
                        if oob:
                            break
                        fac_coords.append(self.coord_index(tuple(nb_site), src_sp))
                    if oob:
                        continue
                    row_terms.append((t.sign, t.mult, tuple(fac_coords)))

                if self.boundary == "reflecting" and self.coalesce_boundary_folds and len(row_terms) > 1:
                    # Coalesce identical (sign, sorted_factors) produced by boundary mirror folding
                    merged: dict[tuple[int, tuple[int, ...]], int] = {}
                    order_keys: list[tuple[int, tuple[int, ...]]] = []
                    for sg, m_val, facs in row_terms:
                        key = (sg, tuple(sorted(facs)))
                        if key not in merged:
                            merged[key] = m_val
                            order_keys.append(key)
                        else:
                            merged[key] += m_val
                    row_terms = [(sg, merged[(sg, cfacs)], cfacs) for (sg, cfacs) in order_keys]

                incoming[dst_coord] = row_terms

        stencil_repr = [
            {
                "sign": t.sign,
                "mult": t.mult,
                "offsets": [list(o) for o in t.offsets],
                "dst_species": t.dst_species,
                "src_species": list(t.src_species) if t.src_species is not None else [0] * len(t.offsets),
            }
            for t in self.terms
        ]
        stencil_hash = hashlib.sha256(
            json.dumps(stencil_repr, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()

        meta = {
            "substrate_type": f"{self.ndim}d_{self.boundary}",
            "shape": list(self.shape),
            "boundary": self.boundary,
            "n_species": self.n_species,
            "max_radius": self.max_radius,
            "stencil_hash": stencil_hash,
            "reflection_symmetric": self.is_reflection_symmetric(),
        }
        return compile_incoming_to_csr(
            n_coords=n,
            incoming=incoming,
            config=self.config,
            name=self.name,
            metadata=meta,
        )


@dataclass(frozen=True)
class GeneralHypergraphSpec:
    """Coordinate-free relational hypergraph specification (Lane 7 and arbitrary graphs)."""

    n_coords: int
    incoming: tuple[tuple[tuple[int, int, tuple[int, ...]], ...], ...]
    config: ArcheConfig = field(default_factory=ArcheConfig.canonical)
    name: str = "general_hypergraph"
    automorphisms: tuple[tuple[int, ...], ...] = ()
    metadata: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_incoming(
        cls,
        n_coords: int,
        incoming: Sequence[Sequence[tuple[int, int, Sequence[int]]]] | Mapping[int, Sequence[tuple[int, int, Sequence[int]]]],
        *,
        config: ArcheConfig | None = None,
        name: str = "general_hypergraph",
        automorphisms: Sequence[Sequence[int]] = (),
        metadata: Mapping[str, Any] | None = None,
    ) -> GeneralHypergraphSpec:
        n = int(n_coords)
        cfg = ArcheConfig.canonical() if config is None else config
        is_map = isinstance(incoming, Mapping)
        norm_rows: list[tuple[tuple[int, int, tuple[int, ...]], ...]] = []
        for i in range(n):
            raw_row = incoming.get(i, ()) if is_map else incoming[i]
            norm_rows.append(tuple((int(sg), int(m), tuple(int(f) for f in fs)) for (sg, m, fs) in raw_row))
        norm_auts = tuple(tuple(int(p) for p in aut) for aut in automorphisms)
        return cls(
            n_coords=n,
            incoming=tuple(norm_rows),
            config=cfg,
            name=name,
            automorphisms=norm_auts,
            metadata=dict(metadata) if metadata is not None else {"substrate_type": "relational_hypergraph"},
        )

    def is_d4_isotropic(self) -> bool:
        """For 2D lattices, check full D4 isotropy (both axis reflections AND 90-degree rotation)."""
        if self.ndim != 2:
            return self.is_reflection_symmetric()
        if not self.is_reflection_symmetric():
            return False
        orig: dict[int, list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]] = defaultdict(list)
        rot90: dict[int, list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]] = defaultdict(list)
        for t in self.terms:
            src_sp = t.src_species if t.src_species is not None else (0,) * len(t.offsets)
            key_o = tuple(sorted((off, sp) for off, sp in zip(t.offsets, src_sp)))
            key_r = tuple(sorted(((-off[1], off[0]), sp) for off, sp in zip(t.offsets, src_sp)))
            orig[t.dst_species].append((t.sign, t.mult, key_o))
            rot90[t.dst_species].append((t.sign, t.mult, key_r))
        for sp in range(self.n_species):
            if sorted(orig[sp]) != sorted(rot90[sp]):
                return False
        return True

    def compile(self) -> ArcheCSR:
        meta = dict(self.metadata)
        meta.setdefault("substrate_type", "relational_hypergraph")
        return compile_incoming_to_csr(
            n_coords=self.n_coords,
            incoming=self.incoming,
            config=self.config,
            name=self.name,
            metadata=meta,
        )


# ---------------------------------------------------------------------------
# ConstraintAuditor: Fail-Closed Section I Physical Constraint Validator
# ---------------------------------------------------------------------------


def _row_canonical_multiset(csr: ArcheCSR, coord: int) -> list[tuple[int, int, tuple[int, ...]]]:
    e_lo = int(csr.row_off[coord])
    e_hi = int(csr.row_off[coord + 1])
    items: list[tuple[int, int, tuple[int, ...]]] = []
    for e_idx in range(e_lo, e_hi):
        sg, mult = decode_edge_meta(csr.edges["meta"][e_idx])
        cfacs = tuple(sorted(edge_factors(csr.edges, e_idx)))
        items.append((sg, mult, cfacs))
    items.sort()
    return items


def check_hypergraph_automorphism(csr: ArcheCSR, perm: Sequence[int]) -> tuple[bool, str]:
    """Verify whether `perm` is an exact hypergraph automorphism of `csr`.

    Matches `TopologicalOrganismRev3Laws.IsHypergraphAut`: incoming hyperedges at `perm[i]`
    must be a permutation of the `perm`-pushed incoming hyperedges at `i` (with canonical factor sets).
    """
    n = csr.n_coords
    if len(perm) != n:
        return False, f"Permutation length {len(perm)} != n_coords {n}"
    seen = np.zeros(n, dtype=np.bool_)
    for p in perm:
        pi = int(p)
        if pi < 0 or pi >= n or seen[pi]:
            return False, f"Not a bijection on 0..{n - 1}"
        seen[pi] = True

    for i in range(n):
        pi = int(perm[i])
        pushed: list[tuple[int, int, tuple[int, ...]]] = []
        for sg, mult, cfacs in _row_canonical_multiset(csr, i):
            pushed.append((sg, mult, tuple(sorted(int(perm[f]) for f in cfacs))))
        pushed.sort()
        actual = _row_canonical_multiset(csr, pi)
        if pushed != actual:
            return False, f"Automorphism mismatch at i={i} -> perm[i]={pi}: expected {pushed[:4]}, got {actual[:4]}"
    return True, "ok"


class ConstraintAuditor:
    """Fail-closed validator enforcing Section I physical constraints on ARCHĒ substrates and runs."""

    @staticmethod
    def audit(
        csr: ArcheCSR,
        *,
        spec: HomogeneousLatticeSpec | GeneralHypergraphSpec | None = None,
        u_schedule: Sequence[np.ndarray | Sequence[float] | None] | None = None,
        strict: bool = True,
    ) -> dict[str, Any]:
        """Audit CSR legality, OL2 discipline, immutability, homogeneity/automorphisms, and autonomy.

        When `strict=True`, raises `GeodesicConstraintError` on the first summary of violations.
        """
        violations: list[dict[str, Any]] = []

        def _fail(code: str, detail: str) -> None:
            violations.append({"code": code, "detail": detail})

        # 1. Immutability & pure-integer Edge16 dtype check (no hidden float/distance/velocity weights)
        if csr.edges.dtype != ONE_LAW_EDGE16_DTYPE:
            _fail("BAD-DTYPE", f"CSR edges dtype {csr.edges.dtype} != ONE_LAW_EDGE16_DTYPE")
        if csr.row_off.flags.writeable or csr.edges.flags.writeable:
            _fail("CSR-MUTABLE", "CSR buffers must be read-only after construction")
        try:
            csr.verify_unmutated()
        except GeodesicConstraintError as exc:
            _fail("CSR-MUTATED", str(exc))

        # 2. Config canonical vs relaxed discipline
        cfg = csr.config
        if cfg.track == "canonical" and len(cfg.relaxed_assumptions) != 0:
            _fail("CANONICAL-DELTA", f"Canonical track has recorded deltas: {cfg.relaxed_assumptions}")
        if cfg.track == "relaxed" and len(cfg.relaxed_assumptions) == 0:
            _fail("RELAXED-UNDOCUMENTED", "Relaxed track must record all assumption deltas")

        # 3. Structural CSR bounds, signs, multiplicities, arities, fan-in, and OL2 distinct-tuple check
        n = csr.n_coords
        roff = csr.row_off
        eds = csr.edges
        if roff.shape != (n + 1,) or int(roff[0]) != 0 or int(roff[-1]) != int(eds.shape[0]):
            _fail("CSR-BOUNDS", "Invalid row_off shape or endpoints")

        max_deg = 0
        max_mult_single = 0
        max_coalesced_mult = 0
        max_arity = 0
        n_ol2_dup_violations = 0
        n_ol2_smuggling_violations = 0
        n_deg_violations = 0

        for i in range(n):
            e_lo = int(roff[i])
            e_hi = int(roff[i + 1])
            if e_hi < e_lo:
                _fail("CSR-NONMONOTONE", f"row_off[{i + 1}] < row_off[{i}]")
                break
            deg = e_hi - e_lo
            if deg > max_deg:
                max_deg = deg
            if deg > cfg.deg_in_max:
                n_deg_violations += 1
                if n_deg_violations <= 4:
                    _fail("DEG-IN-CAP", f"coord {i} has deg_in={deg} > deg_in_max={cfg.deg_in_max}")

            tuple_mult: dict[tuple[int, ...], int] = defaultdict(int)
            seen_sign_tuple: set[tuple[int, tuple[int, ...]]] = set()
            for e_idx in range(e_lo, e_hi):
                j0 = int(eds["j0"][e_idx])
                j1 = int(eds["j1"][e_idx])
                j2 = int(eds["j2"][e_idx])
                if j0 < 0 or j0 >= n:
                    _fail("FACTOR-OOB", f"coord {i} edge {e_idx} j0={j0} out of range")
                if j1 < -1 or j1 >= n:
                    _fail("FACTOR-OOB", f"coord {i} edge {e_idx} j1={j1} out of range")
                if j2 < -1 or j2 >= n:
                    _fail("FACTOR-OOB", f"coord {i} edge {e_idx} j2={j2} out of range")
                if j1 == -1 and j2 != -1:
                    _fail("FACTOR-HOLE", f"coord {i} edge {e_idx} has j1=-1 but j2={j2}")

                facs = edge_factors(eds, e_idx)
                arity = len(facs)
                if arity > max_arity:
                    max_arity = arity
                if arity < 1 or arity > cfg.k_max:
                    _fail("ARITY-CAP", f"coord {i} edge {e_idx} arity={arity} outside 1..{cfg.k_max}")

                sg, mult = decode_edge_meta(eds["meta"][e_idx])
                if sg not in (-1, 0, 1):
                    _fail("BAD-SIGN", f"coord {i} edge {e_idx} illegal sign={sg}")
                if mult < 1 or mult > cfg.m_max:
                    _fail("MULT-CAP", f"coord {i} edge {e_idx} mult={mult} outside 1..{cfg.m_max}")
                if mult > max_mult_single:
                    max_mult_single = mult

                cfacs = tuple(sorted(facs))
                if cfg.enforce_ol2:
                    if (sg, cfacs) in seen_sign_tuple:
                        n_ol2_dup_violations += 1
                        if n_ol2_dup_violations <= 4:
                            _fail(
                                "OL2-DUPLICATE-TUPLE",
                                f"coord {i} has duplicate uncoalesced (sign={sg}, factors={cfacs})",
                            )
                    seen_sign_tuple.add((sg, cfacs))
                tuple_mult[cfacs] += mult

            for cfacs, tot_m in tuple_mult.items():
                if tot_m > max_coalesced_mult:
                    max_coalesced_mult = tot_m
                if cfg.enforce_ol2 and tot_m > cfg.m_max:
                    n_ol2_smuggling_violations += 1
                    if n_ol2_smuggling_violations <= 4:
                        _fail(
                            "OL2-MULTIPLICITY-SMUGGLING",
                            f"coord {i} canonical tuple {cfacs} coalesced mult={tot_m} > m_max={cfg.m_max}",
                        )

        # 4. Translation automorphism & exact spec-match invariance on homogeneous substrates
        translation_automorphism_checked = False
        if isinstance(spec, HomogeneousLatticeSpec):
            if spec.n_coords != n:
                _fail("SPEC-SIZE-MISMATCH", f"spec.n_coords={spec.n_coords} != csr.n_coords={n}")
            else:
                # Exact site-by-site canonical multiset verification against `spec.compile()` (catches BOTH interior AND boundary tampering!)
                ref_csr = spec.compile()
                for i_chk in range(n):
                    if _row_canonical_multiset(csr, i_chk) != _row_canonical_multiset(ref_csr, i_chk):
                        _fail(
                            "SPEC-CSR-MISMATCH",
                            f"coord {i_chk} incoming hyperedges do not match HomogeneousLatticeSpec '{spec.name}' (possible boundary or site tampering)",
                        )
                        break

                if spec.boundary == "periodic":
                    translation_automorphism_checked = True
                    for axis in range(spec.ndim):
                        if spec.shape[axis] <= 1:
                            continue
                        perm = np.empty(n, dtype=np.int32)
                        for site_idx in range(spec.n_sites):
                            rem = site_idx
                            coords_rev: list[int] = []
                            for dim in reversed(spec.shape):
                                coords_rev.append(rem % dim)
                                rem //= dim
                            site = list(reversed(coords_rev))
                            site[axis] = (site[axis] + 1) % spec.shape[axis]
                            dst_site_idx = spec.site_to_linear(tuple(site))
                            for sp in range(spec.n_species):
                                perm[site_idx * spec.n_species + sp] = dst_site_idx * spec.n_species + sp
                        ok, msg = check_hypergraph_automorphism(csr, perm)
                        if not ok:
                            _fail("TRANSLATION-INVARIANCE-BROKEN", f"axis {axis}: {msg}")
                else:
                    # Open or reflecting boundary: also verify interior translation homogeneity
                    translation_automorphism_checked = True
                    rad = spec.max_radius
                    interior_sites: list[tuple[int, ...]] = []
                    for site_idx in range(spec.n_sites):
                        rem = site_idx
                        coords_rev = []
                        for dim in reversed(spec.shape):
                            coords_rev.append(rem % dim)
                            rem //= dim
                        site = tuple(reversed(coords_rev))
                        if all(rad <= c < dim - rad for c, dim in zip(site, spec.shape)):
                            interior_sites.append(site)
                    if len(interior_sites) >= 2:
                        ref_site = interior_sites[0]
                        for sp in range(spec.n_species):
                            ref_coord = spec.coord_index(ref_site, sp)
                            ref_rel = _relative_row_signature(csr, spec, ref_site, ref_coord)
                            for other_site in interior_sites[1:]:
                                other_coord = spec.coord_index(other_site, sp)
                                other_rel = _relative_row_signature(csr, spec, other_site, other_coord)
                                if other_rel != ref_rel:
                                    _fail(
                                        "INTERIOR-HOMOGENEITY-BROKEN",
                                        f"species {sp} interior site {other_site} differs from {ref_site}",
                                    )
                                    break
        elif isinstance(spec, GeneralHypergraphSpec):
            for idx_a, perm in enumerate(spec.automorphisms):
                ok, msg = check_hypergraph_automorphism(csr, perm)
                if not ok:
                    _fail("AUTOMORPHISM-BROKEN", f"declared automorphism #{idx_a}: {msg}")

        # 5. Zero external forcing after t = 0 (exact non-zero check avoiding float64 underflow on tiny Fractions)
        forcing_checked = False
        if u_schedule is not None:
            forcing_checked = True
            for t_idx in range(1, len(u_schedule)):
                u_t = u_schedule[t_idx]
                if u_t is None:
                    continue
                if isinstance(u_t, np.ndarray) and u_t.dtype != object:
                    has_nz = bool(u_t.size > 0 and np.any((u_t != 0) | np.isnan(u_t)))
                    if has_nz:
                        _fail(
                            "FORBIDDEN-FORCING",
                            f"Nonzero or NaN external forcing at t={t_idx}; u(t) must be 0 for all t > 0",
                        )
                        break
                else:
                    flat_items = u_t.ravel().tolist() if isinstance(u_t, np.ndarray) else u_t
                    bad_val = None
                    for item in flat_items:
                        if item != 0:
                            bad_val = item
                            break
                    if bad_val is not None:
                        _fail(
                            "FORBIDDEN-FORCING",
                            f"Nonzero external forcing at t={t_idx} (value={bad_val!r}); u(t) must be 0 for all t > 0",
                        )
                        break

        report = {
            "passed": len(violations) == 0,
            "n_violations": len(violations),
            "violations": violations,
            "track": cfg.track,
            "relaxed_assumptions": list(cfg.relaxed_assumptions),
            "metrics": {
                "n_coords": n,
                "n_edges": csr.n_edges,
                "observed_max_deg_in": max_deg,
                "observed_max_single_mult": max_mult_single,
                "observed_max_coalesced_mult": max_coalesced_mult,
                "observed_max_arity": max_arity,
                "n_ol2_dup_violations": n_ol2_dup_violations,
                "n_ol2_smuggling_violations": n_ol2_smuggling_violations,
                "n_deg_violations": n_deg_violations,
                "translation_automorphism_checked": translation_automorphism_checked,
                "forcing_checked": forcing_checked,
            },
        }
        if strict and not report["passed"]:
            summary = "; ".join(f"{v['code']}: {v['detail']}" for v in violations[:5])
            raise GeodesicConstraintError(f"GEODESIC[AUDIT-FAILED] ({len(violations)} violations): {summary}")
        return report


def _relative_row_signature(
    csr: ArcheCSR,
    spec: HomogeneousLatticeSpec,
    site: tuple[int, ...],
    coord: int,
) -> list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]]:
    """Express incoming terms of an interior lattice coord in relative `(offset, species)` coordinates."""
    e_lo = int(csr.row_off[coord])
    e_hi = int(csr.row_off[coord + 1])
    sig: list[tuple[int, int, tuple[tuple[tuple[int, ...], int], ...]]] = []
    for e_idx in range(e_lo, e_hi):
        sg, mult = decode_edge_meta(csr.edges["meta"][e_idx])
        facs = edge_factors(csr.edges, e_idx)
        rel_facs: list[tuple[tuple[int, ...], int]] = []
        for f_coord in facs:
            f_site_lin, f_sp = divmod(f_coord, spec.n_species)
            rem = f_site_lin
            c_rev: list[int] = []
            for dim in reversed(spec.shape):
                c_rev.append(rem % dim)
                rem //= dim
            f_site = tuple(reversed(c_rev))
            rel_off = tuple(fc - sc for fc, sc in zip(f_site, site))
            rel_facs.append((rel_off, f_sp))
        sig.append((sg, mult, tuple(sorted(rel_facs))))
    sig.sort()
    return sig


# ---------------------------------------------------------------------------
# Three Independent Numerical Steppers: Fraction Oracle, Float32 Exact, Float64 Fast
# ---------------------------------------------------------------------------


def shrink_tau_exact(tau: Fraction, y: Fraction) -> Fraction:
    if y > tau:
        return y - tau
    if y < -tau:
        return y + tau
    return Fraction(0, 1)


def step_exact_fraction(
    csr: ArcheCSR,
    z_prev: Sequence[Fraction] | np.ndarray,
    u: Sequence[Fraction] | np.ndarray | None = None,
) -> list[Fraction]:
    """(c) Exact arbitrary-precision `fractions.Fraction` rational oracle stepper (zero rounding error)."""
    n = csr.n_coords
    check_invariant(len(z_prev) == n, "EXACT-Z-LEN", f"len(z_prev)={len(z_prev)} != {n}")
    z_frac = [z if isinstance(z, Fraction) else Fraction(float(z)) for z in z_prev]
    if u is None:
        u_frac = [Fraction(0, 1)] * n
    else:
        check_invariant(len(u) == n, "EXACT-U-LEN", f"len(u)={len(u)} != {n}")
        u_frac = [x if isinstance(x, Fraction) else Fraction(float(x)) for x in u]

    g = csr.config.g
    g_l = csr.config.g_l
    tau = csr.config.tau
    roff = csr.row_off
    eds = csr.edges

    z_next: list[Fraction] = [Fraction(0, 1)] * n
    for i in range(n):
        s_acc = Fraction(0, 1)
        d_acc = Fraction(0, 1)
        for e_idx in range(int(roff[i]), int(roff[i + 1])):
            sg, mult = decode_edge_meta(eds["meta"][e_idx])
            j0 = int(eds["j0"][e_idx])
            j1 = int(eds["j1"][e_idx])
            j2 = int(eds["j2"][e_idx])
            p = z_frac[j0]
            if j1 >= 0:
                p = p * z_frac[j1]
            if j2 >= 0:
                p = p * z_frac[j2]
            if p == 0:
                continue
            m_frac = Fraction(mult, 1)
            if sg > 0:
                s_acc += m_frac * p
            elif sg < 0:
                s_acc -= m_frac * p
            d_acc += m_frac * abs(p)
        u_i = u_frac[i]
        if u_i == 0 and d_acc == 0:
            z_next[i] = Fraction(0, 1)
        else:
            y_i = (u_i + g * s_acc) / (g_l + abs(u_i) + g * d_acc)
            z_next[i] = shrink_tau_exact(tau, y_i)
    return z_next


def step_f32_csr(
    csr: ArcheCSR,
    z_prev: np.ndarray,
    u: np.ndarray | None = None,
) -> np.ndarray:
    """(b) Exact `0.0`-ULP IEEE-754 `float32` stepper matching `tools/atlas_tools/theia/readout.py:recon_step_f32`."""
    n = csr.n_coords
    zo = np.array(z_prev, dtype=np.float32, copy=True)
    check_invariant(zo.shape == (n,), "F32-Z-SHAPE", f"z_prev shape {zo.shape} != ({n},)")
    if u is None:
        u32 = np.zeros(n, dtype=np.float32)
    else:
        u32 = np.array(u, dtype=np.float32, copy=True)
        check_invariant(u32.shape == (n,), "F32-U-SHAPE", f"u shape {u32.shape} != ({n},)")

    g = csr.config.g_f32
    g_l = csr.config.gl_f32
    tau = csr.config.tau_f32
    roff = csr.row_off
    eds = csr.edges
    deg = roff[1:] - roff[:-1]
    n_edges = int(eds.shape[0])

    if n_edges > 0:
        j0 = eds["j0"]
        j1 = eds["j1"]
        j2 = eds["j2"]
        meta = eds["meta"]
        p = zo[j0].astype(np.float32, copy=True)
        m1 = j1 >= 0
        m2 = j2 >= 0
        if bool(np.any(m1)):
            p[m1] = np.multiply(p[m1], zo[j1[m1]], dtype=np.float32)
        if bool(np.any(m2)):
            p[m2] = np.multiply(p[m2], zo[j2[m2]], dtype=np.float32)
        sign_s = (meta & np.uint32(0xF)).astype(np.int32) - 1
        mult = (meta >> np.uint32(4)).astype(np.float32)
        mp = np.multiply(mult, p, dtype=np.float32)
        am = np.multiply(mult, np.abs(p), dtype=np.float32)
    else:
        p = mp = am = np.zeros(0, dtype=np.float32)
        sign_s = np.zeros(0, dtype=np.int32)

    s_acc = np.zeros(n, dtype=np.float32)
    d_acc = np.zeros(n, dtype=np.float32)

    # Accumulate strictly in CSR slot order `d = 0..max_deg-1` for 0.0-ULP parity with THEIA `recon_step_f32`
    max_deg = int(deg.max()) if n > 0 else 0
    for d in range(max_deg):
        rows = np.flatnonzero(deg > d)
        eidx = roff[rows] + d
        nz = p[eidx] != F32(0.0)
        if not bool(np.any(nz)):
            continue
        r_nz = rows[nz]
        e_nz = eidx[nz]
        sg = sign_s[e_nz]
        pos = sg > 0
        neg = sg < 0
        if bool(np.any(pos)):
            s_acc[r_nz[pos]] = np.add(s_acc[r_nz[pos]], mp[e_nz[pos]], dtype=np.float32)
        if bool(np.any(neg)):
            s_acc[r_nz[neg]] = np.subtract(s_acc[r_nz[neg]], mp[e_nz[neg]], dtype=np.float32)
        d_acc[r_nz] = np.add(d_acc[r_nz], am[e_nz], dtype=np.float32)

    num = np.add(u32, np.multiply(g, s_acc, dtype=np.float32), dtype=np.float32)
    den = np.add(
        np.add(g_l, np.abs(u32), dtype=np.float32),
        np.multiply(g, d_acc, dtype=np.float32),
        dtype=np.float32,
    )
    active = (u32 != F32(0.0)) | (d_acc != F32(0.0))
    y_target = np.zeros(n, dtype=np.float32)
    y_target[active] = np.divide(num[active], den[active], dtype=np.float32)
    z_next = np.where(
        y_target > tau,
        np.subtract(y_target, tau, dtype=np.float32),
        np.where(y_target < F32(-tau), np.add(y_target, tau, dtype=np.float32), F32(0.0)),
    ).astype(np.float32)
    return z_next


class FastCSRStepperF64:
    """(a1) Pre-indexed vectorized NumPy `float64` stepper for arbitrary CSR hypergraphs."""

    def __init__(self, csr: ArcheCSR) -> None:
        self.csr = csr
        self.n = csr.n_coords
        self.g = csr.config.g_f64
        self.g_l = csr.config.gl_f64
        self.tau = csr.config.tau_f64

        eds = csr.edges
        roff = csr.row_off
        deg = roff[1:] - roff[:-1]
        self.n_edges = int(eds.shape[0])
        self.edge_tgt = np.repeat(np.arange(self.n, dtype=np.intp), deg)
        if self.n_edges > 0:
            self.j0 = eds["j0"].astype(np.intp, copy=True)
            self.j1 = eds["j1"].astype(np.intp, copy=True)
            self.j2 = eds["j2"].astype(np.intp, copy=True)
            self.m1 = self.j1 >= 0
            self.m2 = self.j2 >= 0
            self.j1_idx = self.j1[self.m1]
            self.j2_idx = self.j2[self.m2]
            meta = eds["meta"]
            sign_f64 = ((meta & np.uint32(0xF)).astype(np.int32) - 1).astype(np.float64)
            mult_f64 = (meta >> np.uint32(4)).astype(np.float64)
            self.sm_f64 = sign_f64 * mult_f64
            self.m_f64 = mult_f64
        else:
            self.j0 = self.j1 = self.j2 = self.j1_idx = self.j2_idx = np.zeros(0, dtype=np.intp)
            self.m1 = self.m2 = np.zeros(0, dtype=np.bool_)
            self.sm_f64 = self.m_f64 = np.zeros(0, dtype=np.float64)

    def step(self, z_prev: np.ndarray, u: np.ndarray | None = None) -> np.ndarray:
        z = np.asarray(z_prev, dtype=np.float64)
        check_invariant(z.shape == (self.n,), "F64-Z-SHAPE", f"z_prev shape {z.shape} != ({self.n},)")
        if self.n_edges > 0:
            p = z[self.j0].copy()
            if self.j1_idx.size > 0:
                p[self.m1] *= z[self.j1_idx]
            if self.j2_idx.size > 0:
                p[self.m2] *= z[self.j2_idx]
            s_acc = np.bincount(self.edge_tgt, weights=self.sm_f64 * p, minlength=self.n)
            d_acc = np.bincount(self.edge_tgt, weights=self.m_f64 * np.abs(p), minlength=self.n)
        else:
            s_acc = np.zeros(self.n, dtype=np.float64)
            d_acc = np.zeros(self.n, dtype=np.float64)

        if u is None:
            y = (self.g * s_acc) / (self.g_l + self.g * d_acc)
        else:
            u64 = np.asarray(u, dtype=np.float64)
            check_invariant(u64.shape == (self.n,), "F64-U-SHAPE", f"u shape {u64.shape} != ({self.n},)")
            y = (u64 + self.g * s_acc) / (self.g_l + np.abs(u64) + self.g * d_acc)

        tau = self.tau
        if tau == 0.0:
            return y
        return np.where(y > tau, y - tau, np.where(y < -tau, y + tau, 0.0))


def _shift_field(arr: np.ndarray, offset: tuple[int, ...], boundary: str) -> np.ndarray:
    """Shift a spatial lattice array `arr` by `offset` (`out[x] = arr[x + offset]`) without mutating `arr`."""
    if all(o == 0 for o in offset):
        return arr
    if boundary == "periodic":
        # np.roll by -dx moves element at (x + dx) to index x
        return np.roll(arr, shift=tuple(-o for o in offset), axis=tuple(range(len(offset))))

    ndim = len(offset)
    if boundary == "open":
        out = np.zeros_like(arr)
        src_slices: list[slice] = []
        dst_slices: list[slice] = []
        for ax, dx in enumerate(offset):
            dim = arr.shape[ax]
            if abs(dx) >= dim:
                return out
            if dx >= 0:
                src_slices.append(slice(dx, dim))
                dst_slices.append(slice(0, dim - dx))
            else:
                src_slices.append(slice(0, dim + dx))
                dst_slices.append(slice(-dx, dim))
        out[tuple(dst_slices)] = arr[tuple(src_slices)]
        return out

    # Reflecting boundary: precompute reflected index arrays per axis
    idx_grids = []
    for ax, dx in enumerate(offset):
        dim = arr.shape[ax]
        idx_1d = np.array([_reflect_index(i + dx, dim) for i in range(dim)], dtype=np.intp)
        idx_grids.append(idx_1d)
    if ndim == 1:
        return arr[idx_grids[0]]
    if ndim == 2:
        return arr[idx_grids[0][:, None], idx_grids[1][None, :]]
    return arr[idx_grids[0][:, None, None], idx_grids[1][None, :, None], idx_grids[2][None, None, :]]


class FastLatticeStepperF64:
    """(a2) Ultra-fast vectorized NumPy `float64` stencil stepper for `HomogeneousLatticeSpec`.

    Matches `FastCSRStepperF64(spec.compile())` to machine precision (`< 1e-14`) while avoiding
    sparse index scatter/bincount overhead on 1D/2D/3D lattices.
    """

    def __init__(self, spec: HomogeneousLatticeSpec, csr: ArcheCSR | None = None) -> None:
        self.spec = spec
        self.csr = spec.compile() if csr is None else csr
        self.shape = spec.shape
        self.ndim = spec.ndim
        self.boundary = spec.boundary
        self.n_species = spec.n_species
        self.n_coords = spec.n_coords
        self.g = spec.config.g_f64  # type: ignore[union-attr]
        self.g_l = spec.config.gl_f64  # type: ignore[union-attr]
        self.tau = spec.config.tau_f64  # type: ignore[union-attr]

    def step_grid(self, z_grid: np.ndarray, u_grid: np.ndarray | None = None) -> np.ndarray:
        """Step state in spatial grid layout: shape `(*shape,)` if `n_species==1` else `(*shape, n_species)`."""
        if self.n_species == 1:
            check_invariant(z_grid.shape == self.shape, "GRID-SHAPE", f"{z_grid.shape} != {self.shape}")
            z_sp = [np.asarray(z_grid, dtype=np.float64)]
        else:
            exp_shape = (*self.shape, self.n_species)
            check_invariant(z_grid.shape == exp_shape, "GRID-SHAPE", f"{z_grid.shape} != {exp_shape}")
            z_arr = np.asarray(z_grid, dtype=np.float64)
            z_sp = [z_arr[..., s] for s in range(self.n_species)]

        s_acc = [np.zeros(self.shape, dtype=np.float64) for _ in range(self.n_species)]
        d_acc = [np.zeros(self.shape, dtype=np.float64) for _ in range(self.n_species)]

        # Cache shifted fields per (species, offset) within this step
        shift_cache: dict[tuple[int, tuple[int, ...]], np.ndarray] = {}

        def _get_shifted(sp: int, off: tuple[int, ...]) -> np.ndarray:
            key = (sp, off)
            arr = shift_cache.get(key)
            if arr is None:
                arr = _shift_field(z_sp[sp], off, self.boundary)
                shift_cache[key] = arr
            return arr

        for t in self.spec.terms:
            src_sps = t.src_species if t.src_species is not None else (0,) * len(t.offsets)
            p = _get_shifted(src_sps[0], t.offsets[0])
            if len(t.offsets) >= 2:
                p = p * _get_shifted(src_sps[1], t.offsets[1])
            if len(t.offsets) == 3:
                p = p * _get_shifted(src_sps[2], t.offsets[2])
            m = float(t.mult)
            if t.sign > 0:
                s_acc[t.dst_species] += m * p
            elif t.sign < 0:
                s_acc[t.dst_species] -= m * p
            d_acc[t.dst_species] += m * np.abs(p)

        out_sp: list[np.ndarray] = []
        tau = self.tau
        for sp in range(self.n_species):
            if u_grid is None:
                y = (self.g * s_acc[sp]) / (self.g_l + self.g * d_acc[sp])
            else:
                u_s = np.asarray(u_grid if self.n_species == 1 else u_grid[..., sp], dtype=np.float64)
                y = (u_s + self.g * s_acc[sp]) / (self.g_l + np.abs(u_s) + self.g * d_acc[sp])
            if tau == 0.0:
                out_sp.append(y)
            else:
                out_sp.append(np.where(y > tau, y - tau, np.where(y < -tau, y + tau, 0.0)))

        if self.n_species == 1:
            return out_sp[0]
        return np.stack(out_sp, axis=-1)

    def step(self, z_flat: np.ndarray, u_flat: np.ndarray | None = None) -> np.ndarray:
        """Flat 1D state interface matching `FastCSRStepperF64.step`."""
        z_arr = np.asarray(z_flat, dtype=np.float64)
        check_invariant(z_arr.shape == (self.n_coords,), "FLAT-SHAPE", f"{z_arr.shape} != ({self.n_coords},)")
        grid_shape = self.shape if self.n_species == 1 else (*self.shape, self.n_species)
        u_grid = None if u_flat is None else np.asarray(u_flat, dtype=np.float64).reshape(grid_shape)
        return self.step_grid(z_arr.reshape(grid_shape), u_grid=u_grid).reshape(self.n_coords)


def step_f64_csr(csr: ArcheCSR, z_prev: np.ndarray, u: np.ndarray | None = None) -> np.ndarray:
    """Convenience single-step `float64` CSR evaluation."""
    return FastCSRStepperF64(csr).step(z_prev, u=u)


def rollout(
    csr_or_spec: ArcheCSR | HomogeneousLatticeSpec | GeneralHypergraphSpec,
    z0: np.ndarray | Sequence[Fraction],
    steps: int,
    *,
    precision: str = "f64",
    u0: np.ndarray | Sequence[Fraction] | None = None,
    record_every: int = 1,
    audit: bool = True,
    stop_on_extinction: bool = False,
    extinction_tol: float = 0.0,
) -> np.ndarray | list[list[Fraction]]:
    """Run a strictly autonomous (`u(t) = 0` for all `t > 0`) ARCHĒ trajectory rollout.

    Parameters
    ----------
    csr_or_spec : ArcheCSR | HomogeneousLatticeSpec | GeneralHypergraphSpec
        Static substrate specification or compiled `ArcheCSR`.
    z0 : array-like or Sequence[Fraction]
        Initial state at `t = 0`. May be grid-shaped for `HomogeneousLatticeSpec` or flat `(n_coords,)`.
    steps : int
        Number of discrete synchronous updates (`t = 0 -> steps`).
    precision : {"f64", "f32", "exact"}
        Stepper backend (`"f64"` uses `FastLatticeStepperF64` on lattices when `precision=="f64"`).
    u0 : optional array-like
        Optional external boundary kick at `t = 0` ONLY. For all `t >= 1`, `u(t) = 0` is strictly enforced.
    record_every : int
        Record every `record_every`-th step (always includes `t = 0`).
    audit : bool
        If True (default), runs `ConstraintAuditor.audit` fail-closed before stepping and verifies
        zero CSR mutation after completion.
    """
    check_invariant(steps >= 0, "BAD-STEPS", f"steps must be >= 0, got {steps}")
    check_invariant(record_every >= 1, "BAD-RECORD", f"record_every must be >= 1, got {record_every}")
    check_invariant(precision in ("f64", "f32", "exact"), "BAD-PRECISION", f"Unsupported precision={precision!r}")

    spec: HomogeneousLatticeSpec | GeneralHypergraphSpec | None = None
    if isinstance(csr_or_spec, ArcheCSR):
        csr = csr_or_spec
    else:
        spec = csr_or_spec
        csr = spec.compile()

    if audit:
        ConstraintAuditor.audit(csr, spec=spec, strict=True)

    # Determine output shape (preserve spatial grid if lattice spec and z0 was grid-shaped)
    grid_shape: tuple[int, ...] | None = None
    if isinstance(spec, HomogeneousLatticeSpec) and precision != "exact":
        z0_arr = np.asarray(z0)
        exp_grid = spec.shape if spec.n_species == 1 else (*spec.shape, spec.n_species)
        if z0_arr.shape == exp_grid:
            grid_shape = exp_grid

    if precision == "exact":
        if isinstance(z0, np.ndarray):
            z_cur_ex = [Fraction(float(x)) for x in z0.ravel()]
        else:
            z_cur_ex = [x if isinstance(x, Fraction) else Fraction(float(x)) for x in z0]
        check_invariant(len(z_cur_ex) == csr.n_coords, "ROLLOUT-Z0-LEN", f"{len(z_cur_ex)} != {csr.n_coords}")
        u0_ex: list[Fraction] | None = None
        if u0 is not None:
            if isinstance(u0, np.ndarray):
                u0_ex = [Fraction(float(x)) for x in u0.ravel()]
            else:
                u0_ex = [x if isinstance(x, Fraction) else Fraction(float(x)) for x in u0]
        frames_ex: list[list[Fraction]] = [list(z_cur_ex)]
        for t in range(steps):
            z_cur_ex = step_exact_fraction(csr, z_cur_ex, u=u0_ex if t == 0 else None)
            if (t + 1) % record_every == 0:
                frames_ex.append(list(z_cur_ex))
            if stop_on_extinction and all(abs(x) <= extinction_tol for x in z_cur_ex):
                break
        if audit:
            csr.verify_unmutated()
        return frames_ex

    if precision == "f32":
        z_cur32 = np.array(z0, dtype=np.float32, copy=True).reshape(csr.n_coords)
        u0_32 = None if u0 is None else np.array(u0, dtype=np.float32, copy=True).reshape(csr.n_coords)
        frames32: list[np.ndarray] = [z_cur32.copy()]
        for t in range(steps):
            z_cur32 = step_f32_csr(csr, z_cur32, u=u0_32 if t == 0 else None)
            if (t + 1) % record_every == 0:
                frames32.append(z_cur32.copy())
            if stop_on_extinction and float(np.max(np.abs(z_cur32))) <= extinction_tol:
                break
        if audit:
            csr.verify_unmutated()
        out32 = np.stack(frames32, axis=0)
        if grid_shape is not None:
            return out32.reshape((out32.shape[0], *grid_shape))
        return out32

    # precision == "f64"
    if isinstance(spec, HomogeneousLatticeSpec):
        stepper_lat = FastLatticeStepperF64(spec, csr=csr)
        exp_grid = spec.shape if spec.n_species == 1 else (*spec.shape, spec.n_species)
        z_cur_g = np.array(z0, dtype=np.float64, copy=True).reshape(exp_grid)
        u0_g = None if u0 is None else np.array(u0, dtype=np.float64, copy=True).reshape(exp_grid)
        frames64: list[np.ndarray] = [z_cur_g.copy()]
        for t in range(steps):
            z_cur_g = stepper_lat.step_grid(z_cur_g, u_grid=u0_g if t == 0 else None)
            if (t + 1) % record_every == 0:
                frames64.append(z_cur_g.copy())
            if stop_on_extinction and float(np.max(np.abs(z_cur_g))) <= extinction_tol:
                break
        if audit:
            csr.verify_unmutated()
        out64 = np.stack(frames64, axis=0)
        if grid_shape is None:
            return out64.reshape((out64.shape[0], csr.n_coords))
        return out64

    stepper_csr = FastCSRStepperF64(csr)
    z_cur64 = np.array(z0, dtype=np.float64, copy=True).reshape(csr.n_coords)
    u0_64 = None if u0 is None else np.array(u0, dtype=np.float64, copy=True).reshape(csr.n_coords)
    frames_c: list[np.ndarray] = [z_cur64.copy()]
    for t in range(steps):
        z_cur64 = stepper_csr.step(z_cur64, u=u0_64 if t == 0 else None)
        if (t + 1) % record_every == 0:
            frames_c.append(z_cur64.copy())
        if stop_on_extinction and float(np.max(np.abs(z_cur64))) <= extinction_tol:
            break
    if audit:
        csr.verify_unmutated()
    return np.stack(frames_c, axis=0)
