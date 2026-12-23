# SPDX-License-Identifier: Apache-2.0
"""Apply registered standalone prologues to the mixed plan at caller entry."""
from generate import INPUTS, PROGRAM, require
from walk_gen.ct0 import _camel_name


def registered():
    return {line.split("\t")[1] for line in (INPUTS / "regen.tsv").read_text().splitlines()
            if "\t" in line}


def prologue(spec):
    return f"{PROGRAM.card}.Standalone.{_camel_name(spec.symbol)}Prologue"


def emit(caller, plan):
    spec = plan.spec
    block = plan.blocks[0]
    word = block.end
    require(block.start == 0 and block.kind == "fall" and plan.calls and word == plan.calls[0][0],
            "prologue does not end at first BL")
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    name = _camel_name(spec.symbol)
    entry = f"Standalone.{name}"
    listing = f"{PROGRAM.gen}.{name}.listing"
    blocks = f"{PROGRAM.gen}.{name}Blocks"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Start{caller}
public import {ns}.Edge{caller}
public import {prologue(spec)}
public import {PROGRAM.card}.Standalone.{name}Live

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export.KitMem
open {PROGRAM.card}
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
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
      Recorded (EnvelopePlan.access c) E P {word} s u ∧ Standalone.Mapped P u := by
  have placement := placed{caller} hc Shared.args
  obtain ⟨u, _, cur, snap, log, fill⟩ :=
    {entry}.prefix0 (plan := EnvelopePlan.access c) h (Shared.base {listing})
      good det ({entry}.Live.code code) initial.cursor
      (fun j hj => placement.planAt j (Nat.lt_of_lt_of_le hj (by decide)))
  exact ⟨u, ⟨log.run, cur, snap⟩, log, h.memory.atSnapshot snap fill⟩

end {ns}
end
"""
