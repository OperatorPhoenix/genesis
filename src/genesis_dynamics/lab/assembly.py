"""A supplied synchronous circuit. Bind empty input coordinates to producer states."""

from fractions import Fraction as Q

import numpy as np

from .kernel import law
from .runtime import require
from .worlds import audit


def rows(circuit):
    from arche_dynamics.schema import csr_to_exact_incoming

    return [
        [(int(e.sign), int(e.mult), tuple(map(int, e.factors))) for e in row]
        for row in csr_to_exact_incoming(circuit)
    ]


def assemble(parts, links, rate=1, tau=2**-20):
    """Parts are (name, incoming rows, input ports, output ports), links run forward."""
    require(rate == 1 and tau == 2**-20 and parts, "canonical synchronous contract")
    mapping = {}
    flat = []
    origins = []
    for j, (name, bank, inputs, outputs) in enumerate(parts):
        require(
            name and len(bank) and all(0 <= a < len(bank) for a in (*inputs, *outputs)),
            "provenance or port",
        )
        for k, row in enumerate(bank):
            key = (j, k)
            if key in links:
                src = links[key]
                require(
                    not row
                    and k in inputs
                    and src in mapping
                    and src[0] < j
                    and src[1] in parts[src[0]][3],
                    "interface",
                )
                mapping[key] = mapping[src]
            else:
                mapping[key] = len(flat)
                flat.append([])
                origins.append([name, j, k])
        for k, row in enumerate(bank):
            require(
                len(row) <= 64
                and all(
                    s in (0, 1)
                    and 1 <= m <= 8
                    and 1 <= len(ids) <= 3
                    and all((j, i) in mapping for i in ids)
                    for s, m, ids in row
                ),
                "positive native bank",
            )
            for s, m, ids in row:
                flat[mapping[j, k]].append((s, m, tuple(mapping[j, i] for i in ids)))
    require(set(links) <= set(mapping), "missing target")
    csr, st = audit(law.GeneralHypergraphSpec.from_incoming(len(flat), flat))
    return csr, st, mapping, origins, flat


def verify():
    from .bench import owners

    owners()
    from arche_dynamics import _quotient_gluing as glue
    from arche_dynamics import lifters as l
    from arche_dynamics.readout import recon_step_f32

    clock = l.phase_ring(4)
    delay = l.delay_ladder(2)
    bank = {
        "clock": rows(clock),
        "latch": [[(1, 8, (0, 0))]],
        "delay": rows(delay),
        "quorum": rows(l.quorum_tree(5)),
        "rails": rows(l.dual_rail_signed_pair(1)["csr"]),
        "adapter": rows(l.impedance_adapter_diode()),
    }
    parts = [("phase_ring", bank["clock"], [], [0]), ("delay", bank["delay"], [0], [2])]
    csr, st, mapping, origins, flat = assemble(parts, {(1, 0): (0, 0)})
    z = np.zeros(6)
    z[0] = 0.8
    c = z[:4].astype("f")
    d = z[4:].astype("f")
    history = []
    for _ in range(16):
        u = np.r_[c[0], d]
        c = recon_step_f32(clock, c)["z_recon"]
        d = recon_step_f32(delay, u)["z_recon"][1:]
        z = st.step(z)
        require(abs(np.r_[c, d] - z).max() < 2e-6, "composition")
        history.append(z)
    require(history[1][-1] > 0.5 and history[0][-1] == 0, "latency")
    port = l.delay_ladder(1)

    def sheet(name, interval):
        return glue.issue_circuit_chart_datasheet(
            name,
            port,
            target_coords=[1],
            input_intervals={0: interval, 1: (0, 1)},
            consumer_class="relay",
        )

    a = sheet("source", (Q(7, 10), Q(4, 5)))
    claims = []
    for limits in ((Q(1, 2), 1), (0, Q(1, 4))):
        b = sheet("load", limits)
        r = glue.compose_circuit_chart_datasheets(
            a, b, consumer_admitted_interval=limits
        )
        claims.append(
            {"admit": limits, "holds": r["holds"], "emit": a["output_interval_exact"]}
        )
    require([x["holds"] for x in claims] == [True, False], "containment")
    require(
        l.decode_signed_dual_rail(l.encode_signed_dual_rail([Q(-1, 4)])) == [Q(-1, 4)],
        "rails",
    )
    return {
        "components": bank,
        "csr": csr.csr_sha256,
        "flat": flat,
        "origin": origins,
        "ports": [[i, k, m] for (i, k), m in mapping.items()],
        "history": history,
        "contracts": claims,
        "sheet": a["datasheet"],
        "gauge": l.weber_ratiometric_gauge(2, 3),
    }
