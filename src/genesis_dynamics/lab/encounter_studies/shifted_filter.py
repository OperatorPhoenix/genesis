"""Finite symbol checks for a filtered pair walk with a dark moving branch."""

import numpy as np

from .marker_modes import BAR, E, I, J, L, V, electric, require, wedge, write


def exterior(x):
    return x[I[:, None], I] * x[J[:, None], J] - x[J[:, None], I] * x[I[:, None], J]


def check(k, corrections=None):
    s = np.diag(np.exp(-1j * (V @ k)))[list(BAR)]
    u = s @ (2 * np.outer(E, E) - np.eye(8))
    z = exterior(u)
    a = (z + z.conj().T) / 2
    f = (1 + np.cos(k).sum()) / 4
    unit = np.eye(28)
    j = (a + f * unit) @ (a + f * unit) / 4
    r = z @ (unit - (unit - a) @ j / 2)
    # Use S eigenspaces even where the two moving cosines coincide.
    basis = np.linalg.qr(np.stack((E, s @ E), axis=1))[0]
    m = basis @ basis.conj().T

    def project(sign):
        h = (np.eye(8) + sign * s) / 2 @ (np.eye(8) - m)
        return exterior(h + m) - exterior(h) - exterior(m)

    shift = project(1)
    ac = project(-1)
    y = np.diag(electric @ shift @ electric.T).real
    target = (1 - np.cos(k)) / 2 - np.sin(k) ** 2 / (8 * (1 + f))
    dark = j @ L
    w = wedge(E, s @ E)
    d = 2 * w.conj()
    q = (1 + f) ** 2 / 4
    t = np.exp(-1j * k[0])
    operator = t * unit - r @ r @ r
    # Choose no shifted homogeneous component. Treat the acoustic crossing separately.
    field = q * w / (2 * np.vdot(w, w))
    if abs(f) > 1e-12:
        field += np.linalg.solve(operator @ ac + unit - ac, ac @ dark)
    defect = max(
        np.linalg.norm((r - z) @ shift),
        np.linalg.norm(shift @ dark),
        np.linalg.norm((r - (1 - (1 - f) * f * f / 2) * z) @ ac),
        abs(y - target).max(),
        np.linalg.norm(d @ r - d),
        abs(d @ field - q),
        abs(d @ dark - q * (t - 1)),
        np.linalg.norm(operator @ field - dark),
    )
    require(defect < 1e-9 and np.linalg.norm(r, 2) < 1 + 1e-12, "filtered symbol")
    if corrections is not None:
        src = np.array([1] * 6 + [-6, 0])
        correction = -(3 + f) / 32 * np.sqrt(2) * wedge(E, src)
        exact = dark + operator @ correction
        selected = shift @ correction
        predicted = -1j * (3 + f) * np.sin(k) / (16 * (1 + f))
        # From a blank launch the separated transient is minus the free copy.
        transient = -selected
        power = np.linalg.norm(transient) ** 2
        visible = []
        err = max(
            abs(d @ correction - (1 - q)),
            abs(d @ exact - (t - 1)),
            abs(d @ (field + correction) - 1),
            np.linalg.norm(electric @ selected - predicted),
        )
        for _ in range(10):
            visible.append(float(np.linalg.norm(electric @ transient)))
            err = max(
                err, abs(d @ transient), abs(np.linalg.norm(transient) ** 2 - power)
            )
            transient = r @ transient
        require(err < 1e-10, "edge and shifted read")
        corrections.append(
            {"k": k.tolist(), "visible": visible, "shift_stock": power, "error": err}
        )
    return {
        "k": k.tolist(),
        "f": f,
        "shifted": y.tolist(),
        "norm": np.linalg.norm(field),
        "defect": defect,
        "drive": np.linalg.norm(ac @ dark),
        "smoothed": q,
    }


def main():
    corrections = []
    rows = [
        check(np.array(k), corrections)
        for k in (
            (0.3, 0, 0),
            (0, 0.3, 0),
            (0.3, 0.4, -0.5),
            (2, 2.6, 2.3),
            (0.03, 0.04, 0.05),
            (0.003, 0.004, 0.005),
        )
    ]
    rows.extend(
        check(np.array([np.pi / 2, np.pi, np.pi / 2 + h]), corrections)
        for h in [0, 0.1, 0.01, 0.001, 0.0001]
    )
    print(max(r["defect"] for r in rows), rows[0], rows[2], rows[6])
    print(max(row["error"] for row in corrections), corrections[5])
    write(
        "shifted_edge",
        {
            "rows": corrections,
            "scope": "Unit moving solution, norm of E on the isolated negative free transient projected to shifted modes at ticks 0 through 9. Modal only.",
        },
    )
    write(
        "shifted_filter",
        {
            "rows": rows,
            "scope": "Linear symbols only. P=3. No added homogeneous shifted mode, zero acoustic field at f=0.",
        },
    )


if __name__ == "__main__":
    main()
