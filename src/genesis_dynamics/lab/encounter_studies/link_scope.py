"""Conditional link propagation screen for a relative map in the free frame.

On a full weak product each generic link determines one output endpoint
from the other. A change outside one site cannot change that site's output:
start beyond the response range on the opposite side and propagate over
unchanged links. Extend from generic data by continuity. For site maps
the two rank-one products give reciprocal constants on adjacent factors.
On a bi-infinite parity chain each vector participates on both sides,
forcing a common scalar at that site. Exterior identity fixes all scalars.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class LinkScope:
    free_calibration: bool
    continuous_finite_range: bool
    full_weak_product: bool
    independent_site_signs: bool
    zero_mixed_compensation: bool
    exterior_identity: bool

    def requirement(self):
        # The compensation test includes joint correlations. Equal marginals
        # or a post-interaction state with untested sign dependence do not qualify.
        if not all(
            (
                self.free_calibration,
                self.continuous_finite_range,
                self.full_weak_product,
                self.independent_site_signs,
                self.zero_mixed_compensation,
            )
        ):
            return None
        return "identity" if self.exterior_identity else "reciprocal scalings"


def factors(x, y, u, v):
    d = x * u + y * v
    link = -3 * x * u - 8 * x * v + 3 * y * v
    return link - 3 * d, link + 3 * d
