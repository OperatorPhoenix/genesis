"""Finite fibers with explicitly supplied equality, wiring, clock and state grain."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class History:
    name: str
    scope: tuple
    incoming: object
    later: tuple
    states: tuple = ()
    total: object = None


def test_fibers(cases):
    """Exact hashable keys and readouts only. Timed rows are (tick,value).
    states, when supplied, must encode the complete state of the declared
    dynamics, never a partial sensor, tolerance or digest. No cross-clock joins.
    """
    if not cases or len({q.name for q in cases}) != len(cases):
        raise ValueError("distinct histories required")
    scope = cases[0].scope
    if len(scope) < 3 or any(not v for v in scope):
        raise ValueError("wiring clock grain")
    groups = defaultdict(list)
    mergers = defaultdict(list)
    for case in cases:
        if case.scope != scope:
            raise ValueError("mixed scopes")
        for series in (case.later, case.states):
            times = [t for t, _ in series]
            if times != sorted(set(times)) or any(t < 0 for t in times):
                raise ValueError("timestamps")
        if not case.later or case.later[0][0] <= 0:
            raise ValueError("held readouts")
        groups[case.incoming].append(case)
        if case.total is not None:
            for tick, state in case.states:
                mergers[tick, state].append(case)
    splits = []
    pairs = 0
    fibers = []
    for group in groups.values():
        classes = defaultdict(list)
        for item in group:
            classes[item.later].append(item.name)
        fibers.append(list(classes.values()))
        for a, b in combinations(group, 2):
            if [t for t, _ in a.later] != [t for t, _ in b.later]:
                raise ValueError("unmatched horizon")
            pairs += 1
            for (t, x), (_, y) in zip(a.later, b.later, strict=True):
                if x != y:
                    splits.append([a.name, b.name, t])
                    break
    rejected = {}
    for (tick, _), items in mergers.items():
        for a, b in combinations(items, 2):
            if a.total != b.total:
                key = (a.name, b.name)
                rejected[key] = min(tick, rejected.get(key, tick))
    return {
        "scope": scope,
        "groups": fibers,
        "pairs": pairs,
        "splits": splits,
        "status": "conflict" if splits else "survives" if pairs else "untested",
        "reverse": [[a, b, t] for (a, b), t in rejected.items()],
    }
