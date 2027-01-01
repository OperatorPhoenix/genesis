"""Fresh matched survivors. No response or export trajectory before forecast lock."""

import hashlib
import json
import secrets

import numpy as np

from .gap_recoil import materialize, rule, wave
from .late_export import N, flat, isolate, main, mix, powers, require, template, views
from .plane import OUT

CUTS = (2544, 4240, 5616, 6320)
PRIVATE = OUT.parent / "engine" / "strain_reserve"
FILE = OUT / "strain_inputs.npz"


def windows(q, side, fn, st):
    mid = N // 2 + side
    z = q.copy()
    local = slice(mid - 8, mid + 9)
    result = [z[:, local].copy()]
    buf = np.empty_like(z)
    for _ in range(8):
        require(fn(N, 2, z, buf) == 1, "branch")
        result.extend((buf[:, local].copy(), z[:, local].copy()))
    result = np.array(result)
    # Verify all exported registers independently on a 64-site native halo.
    state = materialize(views(q[:, mid - 32 : mid + 32]))
    errors = []
    for i in range(17):
        raw = state[24:41]
        decoded = np.vstack(
            (
                (raw[:, 0] - raw[:, 1]) / 2,
                (raw[:, 8] - raw[:, 9]) / 2,
                raw[:, 22],
                wave(raw[:, :8]),
                wave(raw[:, 8:16]),
            )
        )
        errors.append(abs(decoded - result[i]).max())
        if i < 16:
            state = st.step(state.ravel()).reshape(state.shape)
    require(max(errors) < 1e-12, "native agreement")
    return result, float(max(errors))


def prepare(march, fn, *, comparisons=None, folder=PRIVATE, output=FILE):
    if comparisons is None:
        comparisons = [((t, "pair"), (t, "solo")) for t in CUTS]
    schedule = {}
    for i, comparison in enumerate(comparisons):
        for t, src in comparison:
            require((t, src) not in schedule and t % 16 == 0, "distinct aligned cuts")
            schedule[t, src] = i
    folder.mkdir(exist_ok=True)
    lock = folder / "ids.json"
    if not lock.exists():
        mapping = {}
        for comparison in comparisons:
            for side in (0, 24):
                group = secrets.token_hex(6)
                for t, src in comparison:
                    mapping[f"{t}_{side}_{src}"] = [secrets.token_hex(6), group]
        with lock.open("x") as f:
            json.dump(mapping, f)
    ids = json.loads(lock.read_text())
    _, st = rule(64, "base")
    base = flat(mix(N, 24, 2))
    solo = (
        {s: flat(template(N, 2 if s else 0, s)) for s in (0, 24)}
        if any(src == "solo" for _, src in schedule)
        else {}
    )
    data = []
    prev = 0
    budgets = {}
    for t, src in sorted(schedule):
        if t > prev:
            for q in (base, *solo.values()):
                march(q, t - prev)
        prev = t
        for side in (0, 24):
            raw = base if src == "pair" else solo[side]
            key, match = ids[f"{t}_{side}_{src}"]
            q = isolate(raw, side, 10, "reset")
            require(not q[5:].any() and not q[2:, [0, -1]].any(), "section")
            pair = budgets.setdefault(match, [])
            pair.append(powers(q))
            path = folder / (key + ".npy")
            if path.exists():
                require(np.array_equal(q, np.load(path, allow_pickle=False)), "restart")
            else:
                np.save(path, q, allow_pickle=False)
            local, error = windows(q, side, fn, st)
            data.append((key, match, local, error))
    for pair in budgets.values():
        require(
            len(pair) == 2 and abs(pair[0] - pair[1]).max() < 1e-12, "matched powers"
        )
    keys, groups, local, errors = zip(*sorted(data))
    require(
        len(set(keys)) == 16
        and len(set(groups)) == 8
        and all(groups.count(g) == 2 for g in groups),
        "pairs",
    )
    arrays = {"id": np.array(keys), "match": np.array(groups), "local": np.array(local)}
    if output.exists():
        with np.load(output, allow_pickle=False) as archive:
            require(
                set(archive.files) == set(arrays)
                and all(np.array_equal(archive[k], x) for k, x in arrays.items()),
                "locked inputs",
            )
    else:
        np.savez_compressed(output, **arrays)
    print(
        hashlib.sha256(output.read_bytes()).hexdigest(),
        arrays["local"].shape,
        max(errors),
    )


if __name__ == "__main__":
    main(prepare)
