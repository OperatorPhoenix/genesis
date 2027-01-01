"""Finite local read after an engineered focus. No dynamics or post-read claims."""

from fractions import Fraction as F
from itertools import product

from .stock_filter import require

PIN = "2fd7677d8f6e3646a97615dd80805b7d18fce4b34f1b7fd15dc98692e2f2abe2"
GRADE = "conditional prepared focus at sufficiently large J after fixing both writers"
READ = "normalized B power at J+1, tick 2n+3"
FIELD = "h(J) at tick 2n+1"
DROP = "some common setting lights only plus and lowers its B power versus marker omitted, reversal unchanged"
INVERT = "six B powers recover both target fields per writer via second differences and calibrated neighbor subtraction"
PRICE = "sum of two-sign field averages plus minus reversal divided by G(r*)t² tends above .0022"


def check(doc, cut):
    tau = F(1, 2**20)
    low = 16 * F(13, 100) ** 2 / (F(16, 11) + 32 * F(18, 100) ** 2)
    require(
        doc["pins"] == {"onecut": cut} and F(doc["gain_lower"]) == low > F(1, 10),
        "focus threshold",
    )
    require(36 * (F(33, 32) ** 2 + F(1, 16)) * tau / low < F(1, 2000), "added power")
    require(4 * F(42, 100) * F(87, 100) > 1 + tau * tau, "reader derivative")
    lights = total = 0
    for r, (u, v), sign, b in product(
        (F(i, 100) for i in (13, 14, 15)),
        ((F(20, 29), F(21, 29)), (F(-9, 41), F(40, 41))),
        (-1, 1),
        (0, F(1, 500), F(3, 1000), F(1, 250)),
    ):
        power = F(5, 10**10) + b * b + 2 * sign * b * (2 * v - u) / 100000
        gain = 16 * r * r / (F(16, 11) + 32 * (F(6, 5) * r - tau) ** 2)
        h = max(F(0), gain * power - tau)
        total += 1
        lights += int(h > 0)
    require(
        (total, lights, total - lights) == (doc["tests"], doc["positive"], doc["zero"])
        and 0 < lights < total,
        "active and clipped controls",
    )
    # Independently check the second difference near the actual focus direction.
    # (-.44,.898...) approximated by a rational point on the unit circle.
    u, v = F(-2 * 17 * 4, 17**2 + 4**2), F(17**2 - 4**2, 17**2 + 4**2)
    s, c = F(2, 13), F(1, 1600)
    for h in (F(0), tau / 8, tau / 4):

        def turn(x, y, h=h):
            return ((1 - h * h) * x + 2 * h * y) / (1 + h * h)

        def power_at(k):
            x = turn(F(1, 11000) + k * c * u, F(-1, 7000) + k * c * v)
            y = F(1, 13000) + k * c * s
            return ((3 * x - 4 * y) ** 2 + (4 * x + 3 * y) ** 2) / 25

        value = (power_at(1) + power_at(-1) - 2 * power_at(0)) / (2 * c * c)
        require(
            value - s * s == turn(u, v) ** 2 and value != turn(u, v) ** 2,
            "same-site gather correction",
        )


TRAVEL = "6b40ae3c593c36c0368843890255220130312fc48c546fd3bce46afdcd59e120"
FLIGHT = "conditional finite propagation, fixed writers then sufficiently large J"
SHELL = "reader class j−m≡J mod 2, J+m/4<j<J+m/2, m=floor(J/100), tick 2(n+1+m)"
TRANSFER = "one common setting gives plus ΔL>.1H²>t⁴/(4000000000 J²) and reversed ΔL=0"
REDIRECT = "the unit reader response has unchanged total power, with a compensating deficit outside the shell"


def travel_check(doc, cut, flash):
    require(doc["pins"] == {"oneflash": PIN, "onecut": cut}, "travel dependencies")
    low, high = F(9, 20), F(13, 20)
    # Bounds from sin(low) > low-low³/6 and sin(high) < high.
    require(
        91 * (low - low**3 / 6) ** 2 > 16 and 27 * high**2 < 16,
        "positive speed interval",
    )
    mass = (high - low) * F(7, 22) * F(3, 4)
    require(mass == F(doc["arc_lower"]) > F(1, 25), "rightward projector")
    require(
        F(flash["gain_lower"]) / 2000 > F(1, 20000)
        and F(doc["scaled_price"]) == F(1, 20000) ** 2 / 10,
        "declining travel floor",
    )
    # Encode each rational turn difference with denominator (d²+1)*scale
    # for H=1/d. Use physical offsets, clearing a factor five per walk.
    checked = 0
    for d, (x, y) in product((10**4, 10**8, 10**12), ((-1, 2), (3, 4))):
        wave = {0: (2 * (d * y - x), -2 * (d * x + y))}
        expected = 4 * (x * x + y * y) * (d * d + 1)
        for m in range(25):
            require(
                sum(a * a + b * b for a, b in wave.values()) == expected, "impulse norm"
            )
            checked += 1
            out = {}
            for j in range(-m - 1, m + 2, 2):
                a = wave.get(j - 1, (0, 0))[0]
                b = wave.get(j + 1, (0, 0))[1]
                out[j] = (3 * a - 4 * b, 4 * a + 3 * b)
            wave = out
            expected *= 25
    require(checked == doc["impulse_checks"], "travel control count")


def cases(twin):
    prep = (
        twin.replace("occupied timing only", "occupied writer")
        + ", launch-only truncated left-going A foci near (-1,2)/√5 at J walks n,n+1 in opposite classes, J≤n≤2J, separate histories"
    )
    pair = (
        prep
        + ", calibrated reader 0,±ρ/4 and marker ±(1+g/8)ρ, uniform focus gap 0<g≤1/4"
    )
    sweep = (
        prep
        + ", reader +ρ/4, both marker signs, grid ρ/J² through (1+g/8)ρ including omission, retain all outcomes"
    )
    travel = (
        sweep.replace("reader +ρ/4", "reader k c with k=0,±1 and c=ρ/4")
        + ", ΔL uses reader second difference divided by 2c² minus matching b=0 control per writer"
    )
    yield "travel_shell", TRANSFER, travel, SHELL, FLIGHT, True
    yield "travel_balance", REDIRECT, travel, SHELL, FLIGHT, True
    yield "flash_price", PRICE, pair, FIELD, GRADE, True
    yield "flash_read", INVERT, pair, READ, GRADE, True
    yield "flash_drop", DROP, sweep, READ, GRADE, True
    yield (
        "flash_match",
        "same added settings preserve initial site power and class budgets between writers",
        sweep,
        "initial comparison",
        GRADE,
        True,
    )


def controls(twin):
    scopes = {name: prep for name, _, prep, *_ in cases(twin)}
    pair = scopes["flash_read"]
    travel = scopes["travel_shell"]
    yield "travel_raw", TRANSFER, travel, "raw shell power", FLIGHT
    yield "travel_all", TRANSFER, "arbitrary common marker setting", SHELL, FLIGHT
    yield "travel_late", "persistent marker record", travel, "arbitrarily late", FLIGHT
    yield "travel_gain", "net reader class power gain", travel, SHELL, FLIGHT
    yield "flash_late", "marked receiver returns to nominal", pair, "late clock", GRADE
    yield "flash_raw", INVERT, pair, "one raw B power", GRADE
    yield "flash_spontaneous", DROP, twin, READ, GRADE
    yield "flash_memory", "permanent record", pair, FIELD, GRADE
    yield "flash_grid", DROP, "one fixed marker amplitude", READ, GRADE
