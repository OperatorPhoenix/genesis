"""Preselected independent raw starts on the autonomous selector."""

import functools
import operator

import numpy as np

from .contender import RW, H, W, circuit, ideal, loops, peak
from .flag_square import field
from .triggerport import EDGES, SH, R, U, V, contrast, require, write

SEEDS = (94001, 94002, 94003, 94004)


def prepare(g, seed):
    rng = np.random.default_rng(seed)
    raw = np.full((*SH, g.n), np.nan)

    def draw(a, b, *shape):
        return rng.uniform(a, b, (*SH, *shape))

    raw[..., g.x] = draw(0.1, 1, 7, 8)
    raw[..., g.high : g.high + 8] = draw(0.1, 1, 8)
    for j, n in ((0, 4), (g.aux, 3)):
        raw[..., j : j + 2 * n : 2] = draw(0.14, 0.18, n)
        raw[..., j + 1 : j + 2 * n : 2] = draw(0.04, 0.08, n)
    raw[..., g.fill : g.flags] = draw(0.08, 0.14, 12)
    stages = [list(range(b, b + 58, 2)) for b in g.banks]
    stages[2] += list(range(g.gated[3] - 12, g.gated[3], 2))
    for i in range(3, 8):
        stages[i] += list(range(g.gated[i], g.gated[i] + 24, 2))
    stages[6] += list(range(g.y + 1, g.y + 18, 3))
    stages[7] += list(range(g.turn, g.turn + 24, 2))
    stages[8] += list(range(g.gate, g.gate + 24, 2))
    stages[9] += list(range(g.gate + 24, g.gate + 28, 2))
    idx = np.array(functools.reduce(operator.iadd, stages, []))
    mean = draw(0.08, 0.14, len(idx))
    x = draw(-1e-8, 1e-8, len(idx))
    raw[..., idx] = mean + x
    raw[..., idx + 1] = mean - x
    raw[..., g.h : g.h + 6] = draw(-1e-8, 1e-8, 6)
    raw[..., g.y : g.y + 18 : 3] = draw(-1e-8, 1e-8, 6)
    require(np.isfinite(raw).all(), "all slots")
    return raw, [np.array(j) for j in stages]


def projected(mask, cycles):
    results = []
    for cycle in cycles:
        dirs = [mask[i] for i in cycle]
        displacement = V[dirs].sum(0)
        info = {"sites": cycle, "dirs": dirs, "winding": (displacement // 5).tolist()}
        results.append(info)
        if displacement.any():
            continue
        rhs = np.zeros((*SH, 28))
        p = np.zeros(SH)
        for i in cycle:
            rhs[i] = EDGES[mask[i]]
            p[i] = 0.5
        axes = (0, 1, 2)
        a = np.fft.fftn(rhs, axes=axes)
        for i in np.ndindex(SH):
            a[i] = np.linalg.lstsq(
                np.eye(28) - field(2 * np.pi * np.array(i) / 5), a[i], rcond=1e-11
            )[0]
        w = np.fft.ifftn(a, axes=axes).real
        state = np.concatenate((w, p[..., None]), axis=-1)
        # Linear section at small scale, avoiding the activation branch.
        info["residual"] = peak(ideal(state * 1e-5, mask) * 1e5 - state)
        info["unit_cost"] = np.sum(state**2)
        info["vector"] = state / np.linalg.norm(state)
    return results


def run(g, step, seed):
    raw, stages = prepare(g, seed)
    score = (raw[..., g.x] ** 2).mean(-1)
    order = np.argsort(-score, axis=-1)
    mask = order[..., 0]
    cycles = projected(mask, loops(mask))
    vectors = [
        i.pop("vector") for i in cycles if "vector" in i and i["residual"] < 1e-11
    ]
    forecasts = {}
    history = []
    for t in range(121):
        actual = raw[..., g.x]
        live = (actual[..., 0] > 0).sum(-1)
        sig = contrast(raw, g.banks[0], 29)
        h = raw[..., g.h : g.h + 6]
        means = [(raw[..., j] + raw[..., j + 1]) / 2 for j in stages]
        refs = raw[..., :8]
        aux = raw[..., g.aux :]
        history.append(
            {
                "t": t,
                "phase": t % 10,
                "norm": np.linalg.norm(sig),
                "projection": [np.sum(sig * v) for v in vectors],
                "section_error": peak(sig - forecasts[t]) if t >= 10 else None,
                "mean_errors": [peak(m - U) for m in means],
                "min_mean": min(m.min() for m in means),
                "min_rail": min(
                    min(raw[..., j].min(), raw[..., j + 1].min()) for j in stages
                ),
                "max_contrast": max(
                    peak(raw[..., j] - raw[..., j + 1]) / 2 for j in stages
                ),
                "values": [raw.min(), raw.max()],
                "H": peak(raw[..., g.high : g.high + 8] - H),
                "X": peak(
                    actual - H * (mask[..., None, None] == np.arange(7)[:, None])
                ),
                "unresolved": int((live > 1).sum()),
                "dead": int((live == 0).sum()),
                "fill": peak(raw[..., g.fill : g.flags] - U),
                "U": peak((refs[..., ::2] + refs[..., 1::2]) / 2 - U),
                "r": peak(contrast(raw, 0, 4) - R),
                "W": peak((aux[..., ::2] + aux[..., 1::2]) / 2 - W),
                "rW": peak(contrast(raw, g.aux, 3) - RW),
                "positive_h": [i.tolist() + [h[tuple(i)]] for i in np.argwhere(h > 0)],
            }
        )
        if t == 120:
            break
        forecasts[t + 10] = ideal(sig, mask)
        raw = step.step(raw.ravel()).reshape(raw.shape)
    winner = actual[..., 0].argmax(-1)
    winner[live != 1] = -1
    print(
        seed,
        [len(c["sites"]) for c in cycles],
        len(vectors),
        np.sum(winner != mask),
        history[-1]["section_error"],
        flush=True,
    )
    return {
        "seed": seed,
        "score": score.tolist(),
        "first_two": order[..., :2].tolist(),
        "mask": mask.tolist(),
        "actual": winner.tolist(),
        "cycles": cycles,
        "history": history,
    }


def main():
    g = circuit()
    step, data = g.compile()
    runs = [run(g, step, s) for s in SEEDS]
    write(
        "contender_raw",
        dict(
            **data,
            runs=runs,
            shape=SH,
            scope="PCG64. t0 h supplied, t>=1 h computed. Phase t mod 10 indexes successive section-bank arrivals, error from actual t-10 vs single ideal section. Projection onto each normalized contractible fixed vector passing residual check, not an orthogonal decomposition.",
        ),
    )
    for r in runs:
        require(r["mask"] == r["actual"], "top contender")


if __name__ == "__main__":
    main()
