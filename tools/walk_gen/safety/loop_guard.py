# SPDX-License-Identifier: Apache-2.0
"""Instantiate a runtime count from the reached CBZ, including the zero branch."""
from ..encodings import require
from ..ct0 import _camel_name
from .loop_progress import guard_count
from .equations import projections


def emit(program, data, row, registered):
    c, word = row["caller"], row["word"]
    plan = data.plan
    loop, = [l for l in data.loops if word in l.calls]
    guard, reg, width = loop.guard, loop.guard_source, loop.counter.width
    block = plan.blocks[0]
    require(block.kind == "cbz" and block.end == guard+1 and block.start == 0 and
            block.branch_target == loop.exit, "expected entry guard")
    require(width == 32, "expected low W count")
    require([(a.reg, a.bits) for a in plan.spec.scalars] == [(reg, width)],
            "guard does not test the declared count")
    eq = projections(plan.rows, data.steps, data.snapshots[0])
    out, = [j for j,e in enumerate(data.steps[guard-1].after.regs)
            if 19 <= j < 29 and e and e.root == 1 and e.source == "root" and not e.off]
    count = guard_count(row, loop, "t")
    actual = f"(BitVec.setWidth 32 u.regs.gpr[{reg}])"
    fields = ", ".join(map(str, plan.rows[guard].fields))
    name = _camel_name(plan.spec.symbol)
    live = f"{program.card}.Standalone.{name}LivePrefix"
    require(live.replace(".", "/") + ".lean" in registered, "no registered loaded prefix")
    params = [n for n, _ in data.fields[0][1]]
    ns = program.kernel + ".CallSafety.Gen"
    ident = f"{c}_{word}"
    listing = f"{program.gen}.{name}.listing"
    owner = f"Standalone.{name}"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Rows{c}
public import {live}
public import {program.card}.Standalone.{name}Live
public import CertiFFI.Card.Entry.CallSafety.LoopBranch
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.LoopControl
public import CertiFFI.Card.Entry.RecordedLift

@[expose] public noncomputable section
namespace {ns}.Guard{ident}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open {program.card} {program.gen}.{name}Blocks
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev base := Shared.base {listing}
def countAt (t : StateSnap) := {count}
def candidate (t : StateSnap) := row{ident} (countAt t)
def nextPC (t : StateSnap) :=
  pcAt base (if ((candidate t).count == 0) then {loop.exit} else {guard}+1)

theorem branch {{E : Env}} {{P : BitVec 64 → Prop}} {{plan : AccessPlan}}
    {{a : {owner}.Args}} {{s : State}}
    (placement : CertiFFI.Card.Entry.CallSafety.Layout.Placed plan E base {listing} (fun _ => 8))
    (good : E.Safe) (det : CodeDet E.code)
    (h : {owner}.Ready E P a s) (start : At E (pcAt base 0) s) :
    ∃ t u v, Return.Prefix E {guard} (pcAt base {guard}) s t u ∧
      Recorded plan E P {guard} s u ∧ (candidate t).count = {actual}.toNat ∧
      Recorded plan E P 1 u v ∧ Return.Prefix E ({guard}+1) (nextPC t) s {{t with fl := none}} v ∧
      Recorded plan E P ({guard}+1) s v ∧ Run E ({guard}+1) s v ∧
      Standalone.Filled P t.V ∧ t.sp = s.regs.SP_EL0 + BitVec.ofInt 64 ({row['sp']}) ∧
      t.g[{out}] = s.regs.gpr[0] ∧ (candidate t).count = a.x{reg}.toNat := by
  have code := {owner}.Live.codeOfLookup (E := E) placement.code
  obtain ⟨{''.join(n + ',' for n in params)}u,run0,cur,snap,log,fill,_⟩ :=
    {owner}.LiveChain.prefix0 (plan := plan) h base good det code start
      (fun j hj => placement.planAt j (Nat.lt_of_lt_of_le hj (by decide)))
  let t := block0_out base s.regs.gpr s.regs.SP_EL0 none
    (el0ReadByte? (seeReset s)) {' '.join(params)}
  change atSnap s t u at snap
  have test := Loop.zero{width} (n := (candidate t).count) t.g {reg} (by decide) rfl
  obtain ⟨v,run1,after,moved,event⟩ := Loop.guardStep (P := P) (t := t) placement good det
    {guard} {loop.exit} ⟨{fields}⟩ ((candidate t).count == 0) rfl (by decide +kernel) cur snap test
  have total := log.append event
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
  have input : t.g[{reg}] = s.regs.gpr[{reg}] := {eq.reg(guard, reg, reg)}
  refine ⟨t,u,v,⟨log.run,cur,snap⟩,log,by rw [snap.2.1] <;> rfl,
    event,⟨total.run,after,moved⟩,total,run0.append run1,fill,
    {eq.sp(guard)},{eq.reg(guard, 0, out)},?_⟩
  change (BitVec.setWidth 32 t.g[{reg}]).toNat = a.x{reg}.toNat
  rw [input, BitVec.setWidth_eq_extractLsb' (by decide), h.scalar{reg}]

end {ns}.Guard{ident}
end
"""
