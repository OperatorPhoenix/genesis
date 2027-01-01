"""Bounded supplied machines. Keep microscopic traces alongside reference decoding."""

from fractions import Fraction as Q
from itertools import product

import numpy as np

from .assembly import rows
from .runtime import require

SOURCE = """@state
class State:
    odd: Bool = 0
@inputs
class Inputs:
    bit: Bool = 0
@outputs
class Outputs:
    parity: Bool = 0
def step(state, inputs):
    nxt = state.odd ^ inputs.bit
    return (State(odd=nxt), Outputs(parity=nxt))
"""


def compile_trace(source, inputs):
    from theia_dynamics import program_compiler as pc
    from theia_dynamics import symbolic_bdd as sym

    require(
        isinstance(source, str) and len(source) <= 2048 and 1 <= len(inputs) <= 128,
        "program budget",
    )
    ir = pc.parse_program_to_ir(source)
    symbolic = sym.run_symbolic_bdd_quotient(ir, max_bdd_nodes=20000)
    csr, meta = pc.lower_ir_to_mode_a_csr(ir, use_robdd_folding=True)
    t = pc.run_compiled_program_trace_f32(ir, csr, meta, inputs)
    return {
        "code": source,
        "inputs": inputs,
        "status": symbolic["certificate_status"],
        "wiring": rows(csr),
        "sens": csr.sens_idx,
        "motor": csr.mot_idx,
        "states": t["states_trace"],
        "outputs": t["outputs_trace"],
        "history": t["z_history"],
        "drive": t["u_history"],
    }


def verify():
    from .bench import owners

    owners()
    from arche_dynamics import phase_and_semiconjugacy as p
    from arche_dynamics.readout import recon_step_exact

    from theia_dynamics import fsm_compiler as fsm
    from theia_dynamics import program_compiler, readout
    from theia_dynamics.schema import TheiaRefusal

    inputs = [{"bit": b} for b in (0, 1, 1, 1, 0, 1, 0, 1)]
    parity = compile_trace(SOURCE, inputs)
    expected = np.cumsum([r["bit"] for r in inputs]) % 2
    require(
        parity["status"] == "exact"
        and np.array_equal([r["parity"] for r in parity["outputs"]], expected)
        and np.array_equal([r["odd"] for r in parity["states"]], expected),
        "parity",
    )
    invalid = SOURCE.replace(
        "    nxt =", "    while inputs.bit:\n        pass\n    nxt ="
    )
    try:
        program_compiler.parse_program_to_ir(invalid)
    except TheiaRefusal as e:
        require("PROG-UNBOUNDED-CONTROL" in str(e), "wrong refusal")
        reason = str(e)
    else:
        raise ValueError("unbounded program admitted")
    bdd, names = fsm.compile_boolean_expr_to_robdd("a ^ b")
    trials = []
    for bits in product([0, 1], repeat=2):
        pack = fsm.compile_robdd_to_positive_cone_hypergraph(
            bdd, var_names=names, input_bits=bits
        )
        z = np.array(pack["default_z"], "f")
        for _ in range(pack["settle_ticks"]):
            z = readout.recon_step_f32(pack["csr"], z)["z_recon"]
        rails = z[list(pack["root_rails"])]
        require(
            int(rails.argmax()) == sum(bits) % 2
            and rails.max() > 0.4
            and rails.min() == 0,
            "FSM",
        )
        trials.append([bits, rails])
    instr = p.MinskyInstr
    prog = [instr("inc", 0, 1), instr("dec_jz", 0, 1, 2), instr("halt")]
    inc, csr = p.compile_minsky_hypergraph(2, prog)
    cfg = (0, 0, 0)
    z = p.encode_minsky_exact(3, 2, Q(3, 4), cfg)
    history = []
    for _ in range(5):
        history.append(cfg)
        cfg = p.minsky_step_reference(prog, cfg)
        z = recon_step_exact(inc, z)["z_recon"]
        require(p.decode_minsky_state(3, 2, z) == cfg, "counter")
    return {
        "program": parity,
        "reference": expected,
        "rejected": invalid,
        "reason": reason,
        "fsm": trials,
        "counter": history,
        "counter_wiring": rows(csr),
    }
