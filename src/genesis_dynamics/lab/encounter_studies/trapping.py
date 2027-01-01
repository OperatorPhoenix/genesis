"""Screen a proposed translated return. Finite continuity evidence, no dynamics."""

import numpy as np


def screen(density, flux, *, clock, rule, atol=1e-12):
    """Arrays (frames,2,sites) and (frames-1,2,sites) in E,P order.
    The oriented cut after the last site must carry no current. A failed
    necessary condition rejects only the specified interval and currents.
    """
    d, f = (np.asarray(x, float) for x in (density, flux))
    if (
        not rule
        or not clock
        or not np.isfinite(atol)
        or atol <= 0
        or d.ndim != 3
        or d.shape[1] != 2
        or min(d.shape[0], d.shape[2]) < 2
        or f.shape != (len(d) - 1, 2, d.shape[2])
        or not np.isfinite(d).all()
        or not np.isfinite(f).all()
    ):
        raise ValueError("paired local densities and oriented currents required")
    result = {"rule": rule, "clock": clock, "ticks": len(f), "status": "missing"}
    residuals = {
        "continuity": float(abs(np.diff(d, axis=0) - np.roll(f, 1, axis=2) + f).max()),
        "seam": float(abs(f[:, :, -1]).max()),
        "totals": float(abs(d.sum(2) - d[0].sum(1)).max()),
    }
    result["checks"] = residuals
    if max(residuals.values()) > atol:
        return result
    E, P = d[0].sum(1)
    M, B = (d @ np.arange(d.shape[2])).T
    U, L = f.sum(2).T
    jump = np.diff(E * B - P * M)
    predicted = E * L - P * U
    error = float(abs(jump - predicted).max())
    drift = float(predicted.mean())
    result.update(
        E=float(E),
        P=float(P),
        U=float(U.mean()),
        L=float(L.mean()),
        moment_error=error,
        mean=drift,
    )
    if error <= atol:
        result["status"] = "reject" if abs(drift) > atol else "unresolved"
    return result


def free_reference(N, E, P, *, compatible):
    """Conditional cost to cancel a free Carry drift at unchanged totals."""
    if not compatible or not (E > 0 and N > 0 and np.isfinite([E, N, P]).all()):
        return None
    G = E * (E - 0.64 * N) - P**2
    if G <= 0:
        return None
    return {
        "G": float(G),
        "required_mean_change": float(-G),
        "release_coefficient": float(G / E**2),
    }
