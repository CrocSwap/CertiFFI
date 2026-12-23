# SPDX-License-Identifier: Apache-2.0
"""Apply registered standalone prologues to the mixed plan at caller entry."""
from generate import INPUTS, PROGRAM, require
from walk_gen.ct0 import _camel_name


def registered():
    return {line.split("\t")[1] for line in (INPUTS / "regen.tsv").read_text().splitlines()
            if "\t" in line}


def prologue(spec):
    return f"{PROGRAM.card}.Standalone.{_camel_name(spec.symbol)}Prologue"


def fill_steps(snapshots):
    """Expose the block's memory updates before applying the patch lemma."""
    writes = [post[-1] for _, _, pre, post in snapshots if pre[-1] != post[-1]]
    if not writes:
        return ""
    names = " ".join(view.lstrip("(").split()[0] for view in reversed(writes))
    return (f"    change Standalone.Filled P {writes[-1]}\n"
            f"    unfold {names}\n" + "    apply Standalone.Filled.patchAt\n" * len(writes))


def emit(caller, plan, *, replay=None):
    spec = plan.spec
    block = plan.blocks[0]
    word = block.end
    at_loop = replay and any(loop.head == word and plan.calls[0][0] in loop.calls
                             for loop in replay.loops)
    require(block.start == 0 and block.kind == "fall" and (word == plan.calls[0][0] or at_loop),
            "prologue does not end at first BL or loop header")
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    name = _camel_name(spec.symbol)
    entry = f"Standalone.{name}"
    listing = f"{PROGRAM.gen}.{name}.listing"
    blocks = f"{PROGRAM.gen}.{name}Blocks"
    dep = prologue(spec)
    opens = ""
    extra = f" ∧ Run E {word} s u" if at_loop else ""
    witness = ", run" if at_loop else ""
    proof = f"""  obtain ⟨u, _, cur, snap, log, fill⟩ :=
    {entry}.prefix0 (plan := EnvelopePlan.access c) h (Shared.base {listing})
      good det ({entry}.Live.code code) initial.cursor
      (fun j hj => placement.planAt j (Nat.lt_of_lt_of_le hj (by decide)))
  exact ⟨u, ⟨log.run, cur, snap⟩, log, h.memory.atSnapshot snap fill⟩"""
    if replay is not None:
        from walk_gen.safety.equations import projections
        require(not replay.fields[0][1], "entry loads require byte witnesses")
        eq = projections(plan.rows, replay.steps, replay.snapshots[0])
        dep = f"""{PROGRAM.gen}.{name}Record0
public import CertiFFI.Card.Entry.CallSafety.Prepare
public import CertiFFI.Card.Entry.CallSafety.TransferOps"""
        opens = f"""open {blocks} {PROGRAM.gen}.{name}Records
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
"""
        body = replay.block(0, address=eq.address, sp=eq.sp, code=f"{entry}.Live.code code",
                            at_pc="initial.cursor", initial="initial.snap", plan="EnvelopePlan.access c")
        fill = fill_steps(replay.snapshots[0])
        proof = f"""  let base := Shared.base {listing}
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
{body}  have fill : Standalone.Filled P t.V := by
{fill}    exact h.memory.present
  exact ⟨u, ⟨record.run, cur, snap⟩, record, h.memory.atSnapshot snap fill{witness}⟩"""
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Start{caller}
public import {ns}.Edge{caller}
public import {dep}
public import {PROGRAM.card}.Standalone.{name}Live

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export.KitMem
open {PROGRAM.card}
{opens}open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def snapshot{caller} (s : State) : StateSnap :=
  {blocks}.block0_out (Shared.base {listing})
    s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s))

theorem prefix{caller} {{c : CT0Route.Context}} (hc : c.base = Shared.base)
    {{E : Env}} {{P : BitVec 64 → Prop}} {{z : {entry}.Args}} {{s : State}}
    (h : {entry}.Ready E P z s) (good : E.Safe) (det : CodeDet E.code)
    (code : Standalone.LinkedCode E)
    (initial : Prefix E 0 (locate {caller} + BitVec.ofNat 64 (4 * 0)) s (Entries.initialSnap s) s) :
    ∃ u, Prefix E {word} (locate {caller} + BitVec.ofNat 64 (4 * {word})) s (snapshot{caller} s) u ∧
      Recorded (EnvelopePlan.access c) E P {word} s u ∧ Standalone.Mapped P u{extra} := by
  have placement := placed{caller} hc Shared.args
{proof}

end {ns}
end
"""
