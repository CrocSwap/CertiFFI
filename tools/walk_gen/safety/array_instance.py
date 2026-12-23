# SPDX-License-Identifier: Apache-2.0
"""Emit the typed prefix-fold connection for a decoded post-increment sum.

The caller supplies the semantic entry and iteration theorems. The shape alone
never certifies memory, a reachable prefix, or a loop invariant.
"""
from ..encodings import require


def _supported(s):
    require(s.kind == "countdown" and s.width == 64 and s.counter_step == -1 and
            s.bound == s.zero == 0 and s.zero_target == s.exit and
            s.guard_source == s.counter, "requires a zero-guarded unit countdown")
    require(s.op == "addShift" and s.element_size == s.stride == 8,
            "requires a 64-bit post-indexed addition")
    require(s.cursor_init is not None, "requires an explicit cursor copy")
    require(s.head == s.guard + 1 and s.exit == s.latch + 1 and
            s.enter_cost == s.head and s.body_cost == s.exit - s.head and
            sorted([s.cursor_init, s.init]) == list(range(s.guard)) and
            (s.load, s.update, s.decrement, s.latch) == tuple(range(s.head, s.exit)),
            "requires a linear entry and single backedge")
    regs = [s.cursor, s.element, s.counter, s.accumulator]
    require(len(set(regs)) == 4 and all(0 <= k < 31 for k in regs+[s.base]),
            "invalid live register assignment")
    require(s.base != s.counter and (s.base != s.accumulator or s.cursor_init < s.init),
            "entry value overwritten before use")


def checked_forms(rows, s):
    """The proof uses a narrower instruction set than loop discovery."""
    _supported(s)
    require(0 <= s.exit < len(rows), "missing exit")
    forms = {
        s.cursor_init: ("orr", (1, 0, s.base, 0, 31, s.cursor)),
        s.init: ("movz", (1, 0, s.zero, s.accumulator)),
        s.guard: ("cbz", (1, s.zero_target - s.guard, s.counter)),
        s.load: ("ldrPost", (1, s.stride, s.cursor, s.element)),
        s.update: ("addShift", (1, 0, s.element, 0, s.accumulator, s.accumulator)),
        s.decrement: ("subsImm", (1, s.counter, s.counter, 1, 0)),
        s.latch: ("condBranch", ((s.head - s.latch) % (1 << 19), 1)),
    }
    for i, (tag, fields) in forms.items():
        require((rows[i].tag, rows[i].fields) == (tag, fields),
                f"word {i} does not match required {tag} form and operands")
    return forms


def head(shape, *, regs, state, accumulator, length, index):
    """Machine component of the consumed-prefix invariant."""
    _supported(shape)
    s = shape
    return (f"{regs}[{s.accumulator}] = {accumulator} ∧ "
            f"{regs}[{s.counter}].toNat = {length} - {index} ∧ "
            f"{regs}[{s.cursor}] = {state}.regs.gpr[{s.base}] + "
            f"BitVec.ofNat 64 ({s.stride} * {index})")


def emit_binding(rows, shape, *, listing):
    """Lean proof obligations reconstructed from inferred fields, not raw tags."""
    s = shape
    forms = checked_forms(rows, s)
    ops = {i: f".{tag} ⟨{','.join(map(str, fields))}⟩"
           for i, (tag, fields) in forms.items()}
    checks = [f"  have : ({listing}).count = {len(rows)} := by decide +kernel"]
    for i, op in sorted(ops.items()):
        checks.extend([
            f"  have : ({listing}).words {i} = {rows[i].word:#010x}#32 := by decide +kernel",
            f"  have : ({listing}).op {i} = {op} := by rfl",
            f"  have : ({listing}).ValidAt {i} := by constructor <;> decide +kernel"])
    return "\n".join(checks)


def emit(rows, shape, *, listing, site, enter, body, head_term, xs, inv, model,
         init, step, exit_eq):
    """Proof block under caller-supplied list, invariant and execution inputs."""
    s = shape
    checks = emit_binding(rows, shape, listing=listing)
    return f"""{checks}
  refine Loop.array (enterCost := {s.enter_cost}) (head := {site} {s.head})
    {xs} {inv} {model} (· + ·) {s.zero} ({head_term}) ({head_term} {xs}.length)
    {s.body_cost} {init} {step} {exit_eq} ?_ ?_ ?_ ?_
  · intro empty
    simpa [empty] using {enter}
  · intro pos
    simpa [Nat.ne_of_gt pos] using {enter}
  · intro i hi
    simpa [hi] using {body} i (by omega) ({inv} ({xs}.take i))
  · intro i hi
    simpa [hi] using {body} i (by omega) ({inv} ({xs}.take i))"""
