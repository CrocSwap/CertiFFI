/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.StructureTop
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DStart
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DCycle

/-! # User Lane L5D (`#373` `LaneTripleStart`, `#374` `LaneTripleCycle`): LD3 TopLevel & `ld3Count` -/

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Proof.Structure (laneTriple_ld3Count_fiber laneTriple_refutes_entryOffsetFP laneTriple_refutes_laneAgree0)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Structure CertiFFI.Card.Execution.Proof.Structure
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Forms.Impl.Forms

namespace CertiFFI.Card.Execution.Release.Export.LaneTripleClosed
set_option autoImplicit false

private theorem targets_rt0 {y : SimdStructure.Ld3Lane.Fields} (hrt : y.rt = 0#5) :
    [targetReg y.rt, nextVectorReg (targetReg y.rt)] = [0, 1] := by
  rw [hrt]; decide

/-- **D1227 `LaneTripleStart` (Row 373)**: varying low `V0, V1` over `BitVec 128 × BitVec 128`
yields an injective `UserRegs` family all agreeing outside `[0, 1]` with the `TopLevel` end state
of a scoped `L1CycleStartPremises357S` + `CfgScope` `LD3Lane` (`rt = 0`) cycle. -/
theorem laneTripleStart_scope_fiber {real : Type} [SailReal real] [SailReal.Laws real]
    {base t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory fullInventory base c acc)
    (cfg : CfgScope base)
    (hc : (__TopLevel (real := real) () : SailM Unit) base = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (y : SimdStructure.Ld3Lane.Fields) (hrt : y.rt = 0#5)
    (obs : cycleA64Word base = some (SimdStructure.Ld3Lane.encode y)) :
    LaneAgree [0, 1] (projRegs base) (projRegs t) ∧
    (∀ v0 v1 : BitVec 128, LaneAgree [0, 1] (projRegs (tripleStart base v0 v1)) (projRegs t)) ∧
    Function.Injective (fun p : BitVec 128 × BitVec 128 =>
      projRegs (tripleStart base p.1 p.2)) ∧
    EntryHostPC base t := by
  obtain ⟨hag0, hpc⟩ := topLd3Lane start cfg hc nz y obs
  rw [targets_rt0 hrt] at hag0
  refine ⟨hag0, ?_, tripleStart_projRegs_inj base, hpc⟩
  intro v0 v1
  refine ⟨hag0.1, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  rw [tripleStart_vlow_other base v0 v1 hj.1 hj.2]
  exact hag0.2 j (by simp [hj.1, hj.2])

/-- **D1227 `LaneTripleCycle` (Row 374)**: scoped `TopLevel` `LD3Lane` (`rt = 0`) cycle produces
an injective `2^128` `ld3Count` fiber (`BitVec 64 × BitVec 64 ↪ UserRegs`) under `LaneAgree [0, 1]`,
refuting `EntryOffsetFP` at EC=0x24 and `LaneAgree [0]` whenever `V0, V1` low lanes are overwritten
with zeros. -/
theorem laneTripleCycle_topLevel_ld3Count {real : Type} [SailReal real] [SailReal.Laws real]
    {base t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory fullInventory base c acc)
    (cfg : CfgScope base)
    (hc : (__TopLevel (real := real) () : SailM Unit) base = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (y : SimdStructure.Ld3Lane.Fields) (hrt : y.rt = 0#5)
    (obs : cycleA64Word base = some (SimdStructure.Ld3Lane.encode y))
    (hi0 hi1 : BitVec 64) :
    LaneAgree [0, 1] (projRegs base) (projRegs t) ∧
    EntryHostPC base t ∧
    (∃ f : BitVec 64 × BitVec 64 → UserRegs,
      Function.Injective f ∧ ∀ p, LaneAgree [0, 1] (f p) (projRegs t)) ∧
    (∀ lo0 lo1 : BitVec 64,
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 →
      (projRegs t).vlow 0 = hi0 +++ 0#64 →
      (projRegs t).vlow 1 = hi1 +++ 0#64 →
      (lo0 ≠ 0#64 ∨ lo1 ≠ 0#64) →
      ¬ EntryOffsetFP (tripleStartLo64 base hi0 hi1 lo0 lo1) t) ∧
    (∀ lo0 lo1 : BitVec 64,
      (projRegs t).vlow 1 = hi1 +++ 0#64 →
      lo1 ≠ 0#64 →
      ¬ LaneAgree [0] (projRegs (tripleStartLo64 base hi0 hi1 lo0 lo1)) (projRegs t)) := by
  obtain ⟨hag0, hpc⟩ := topLd3Lane start cfg hc nz y obs
  rw [targets_rt0 hrt] at hag0
  exact ⟨hag0, hpc, laneTriple_ld3Count_fiber hi0 hi1 hag0,
    fun lo0 lo1 ec ht0 ht1 hne => laneTriple_refutes_entryOffsetFP ec ht0 ht1 hne,
    fun lo0 lo1 ht1 h1 => laneTriple_refutes_laneAgree0 ht1 h1⟩

end CertiFFI.Card.Execution.Release.Export.LaneTripleClosed
end
