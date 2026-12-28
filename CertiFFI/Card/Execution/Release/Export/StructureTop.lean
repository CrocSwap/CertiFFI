/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.LaneFault
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Memory.Lanes.SingleWord
public import CertiFFI.Card.Execution.Release.Export.FullCensus
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Memory.Lanes (singleLoad_form singleLoad_of_mask)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (fullRetry)
open IsaWitness.Release.Export.Memory.Lanes (singleLoad)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts


open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved
open IsaWitness.Forms.Impl.Forms

theorem singleCycle (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (obs : cycleA64Word s = some w) (kind : singleLoad w) :
    (projRegs t = projRegs s ∨ StructureEntry real inv s t) ∧ EntryHostPC s t := by
  have scope : S3RunScope real @LandScopeQ357S inv s := scope357 start
  have ctl := IsaWitness.Export.C2.cfgAtControlLocal
  have fetch := IsaWitness.Export.S4.s4_fetchInstr
  refine ⟨?_, CertiFFI.Card.Execution.Release.Export.Host.entryHostPC_actual ctl fetch start cfg scope hc⟩
  rcases cycleCases ctl fetch start cfg wr scope hc nz with eq |
    ⟨f, x, dr, word, r, d, cs, u, reach, form, _, pre, err⟩
  · exact .inl eq
  have same := Option.some.inj (obs.symm.trans (observedWord start f x dr word reach))
  have h := singleLoad_form form (same ▸ kind)
  rcases err with ⟨e, run, hk, hw, eq⟩ | ⟨run, hel, finish⟩
  · have reg := (structureCase start reach form h u).1 e run hk hw
    exact .inl (eq.trans (reg.trans pre))
  exact (reachedEntry start reach form h run hel finish).imp_right And.left

theorem topLd1LanePost (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (y : SimdStructure.Ld1LanePost.Fields)
    (obs : cycleA64Word s = some (SimdStructure.Ld1LanePost.encode y)) :
    projRegs t = projRegs s ∧
      EntryHostPC s t := by
  have kind := singleLoad_of_mask (f := SimdStructure.Ld1LanePost.form)
    (ld1LanePost_encode_mask y) (by decide +kernel) (by decide +kernel)
  obtain ⟨out,host⟩ :=
    singleCycle start cfg (fullRetry s c acc) hc nz obs kind
  refine ⟨?_,host⟩
  rcases out with eq | entry
  · exact eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld1LanePost y fault

theorem topLd2Lane (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (y : SimdStructure.Ld2Lane.Fields)
    (obs : cycleA64Word s = some (SimdStructure.Ld2Lane.encode y)) :
    LaneAgree [targetReg y.rt] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  have kind := singleLoad_of_mask (f := SimdStructure.Ld2Lane.form)
    (ld2Lane_encode_mask y) (by decide +kernel) (by decide +kernel)
  obtain ⟨out,host⟩ :=
    singleCycle start cfg (fullRetry s c acc) hc nz obs kind
  refine ⟨?_,host⟩
  rcases out with eq | entry
  · exact LaneAgree.of_eq eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld2Lane y fault

theorem topLd3Lane (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (y : SimdStructure.Ld3Lane.Fields)
    (obs : cycleA64Word s = some (SimdStructure.Ld3Lane.encode y)) :
    LaneAgree [targetReg y.rt, nextVectorReg (targetReg y.rt)] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  have kind := singleLoad_of_mask (f := SimdStructure.Ld3Lane.form)
    (ld3Lane_encode_mask y) (by decide +kernel) (by decide +kernel)
  obtain ⟨out,host⟩ :=
    singleCycle start cfg (fullRetry s c acc) hc nz obs kind
  refine ⟨?_,host⟩
  rcases out with eq | entry
  · exact LaneAgree.of_eq eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld3Lane y fault

theorem topLd4Lane (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (y : SimdStructure.Ld4Lane.Fields)
    (obs : cycleA64Word s = some (SimdStructure.Ld4Lane.encode y)) :
    LaneAgree [targetReg y.rt, nextVectorReg (targetReg y.rt),
      nextVectorReg (nextVectorReg (targetReg y.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  have kind := singleLoad_of_mask (f := SimdStructure.Ld4Lane.form)
    (ld4Lane_encode_mask y) (by decide +kernel) (by decide +kernel)
  obtain ⟨out,host⟩ :=
    singleCycle start cfg (fullRetry s c acc) hc nz obs kind
  refine ⟨?_,host⟩
  rcases out with eq | entry
  · exact LaneAgree.of_eq eq
  · obtain ⟨_,_,_,_,_,_,_,v,_,_,seen,_,_,_,_,_,same,fault⟩ := entry
    have word := Option.some.inj ((observedWord start _ _ _ _ seen).symm.trans obs)
    rw [word] at fault
    rw [same]
    exact IsaWitness.Release.Export.LaneFault.ld4Lane y fault

theorem singleFaultPC (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (obs : cycleA64Word s = some w) (kind : singleLoad w) :
    (projRegs t).pc = (projRegs s).pc ∧ elrAt t.regs = s.regs._PC ∧ EntryHostPC s t := by
  obtain ⟨out,host⟩ := singleCycle start cfg (fullRetry s c acc) hc nz obs kind
  have el := (l1CycleStart357S_toS3HypFullG start).ready.el0
  rcases out with eq | entry
  · have pc : (projRegs t).pc = (projRegs s).pc := by rw [eq]
    exact ⟨pc, by simpa [projRegs,el,nz] using pc, host⟩
  exact ⟨entry.abortPc,entry.abortElr el nz,host⟩

end CertiFFI.Card.Execution.Memory.Lanes
