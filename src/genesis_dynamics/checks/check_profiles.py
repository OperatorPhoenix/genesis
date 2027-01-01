"""Direct checks for finite sign supports and off-shell strobe profiles."""
from itertools import product

import numpy as np

from genesis_dynamics.lab.encounter_studies import fabric
from genesis_dynamics.lab.runtime import require
from .check_plane import tick


def supports():
    for n in [4, *range(6, 161)]:
        m, d = divmod(n, 2)
        cells = {(i, 0) for i in range(d, m)} | {(i, 1) for i in range(m)}
        cells |= {(i, 2) for i in range(2*d)}
        z = {(-1-2*i, 2*j) for i, j in cells}
        require(len(z) == n and tick(z) == {(x-2, y+2) for x, y in z}, "translator")
    for k in range(1, 13):
        for bits in product((0, 1), repeat=k):
            for start in (0, 1):
                x = {start+i for i, b in enumerate(bits) if b}
                if x:
                    require(len(fabric.step(x)) >= 2, "line bound")
    print("Line minimum and size 4, 6 through 160 PASS")


def profiles():
    # Compose two ticks of the compiled two-channel rule along each
    # axis. The second initial rail is arbitrary at this strobe.
    n, origin, a = 160, 40, .4434929834323936
    _, st = fabric.build(n)
    bg = np.where(np.arange(n) % 8 < 4, 1., -1.)
    vacuum = np.outer(bg, bg)

    def axis(z):
        def row(x):
            state = np.zeros((n, 2))
            state[:, 0] = x
            return st.step(st.step(state.ravel()))[::2]
        return np.stack([row(x) for x in z])

    def run(d, end):
        z = a*vacuum
        z[origin, origin] = 0
        z[origin-d, origin-d] = 0
        log = []
        for t in range(1, end+1):
            z = axis(axis(z).T).T
            idx = origin+2*t-np.arange(36)
            log.append((z*vacuum)[np.ix_(idx, idx)])
        return np.stack(log)

    single, pair = run(0, 22), run(20, 22)
    require(np.array_equal(single[:, :20], pair[:, :20]) and
            np.array_equal(single[:, :, :20], pair[:, :, :20]), "leading disturbance")
    delta = pair[-1, 20, 21]-single[-1, 0, 1]
    excess = delta-single[-1, 20, 21]+a
    require(4.39e-8 < delta < 4.44e-8 and -1.05e-8 < excess < -9.88e-9, "response")
    for d, t, sign in ((16, 5, -1), (18, 7, 1)):
        z = run(d, t)
        require(z[-1, d, d]*sign > 0, "follower sign")
    print("Compiled profile check PASS. Follower difference", delta, "mixed", excess)


if __name__ == "__main__":
    supports()
    profiles()
