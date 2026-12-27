/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.EntryFlagsCycle
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (entryStatusChanged)
open IsaWitness.Release.Export.SysCensusRest (systemSys)
open IsaWitness.Release.Export.SystemCases (systemUserSys)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000


open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SysCensusRest
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
def dispatchWord (s : State) : Bool :=
  (cycleA64Word s).any fun w => (systemUserSys ++ systemSys).any (fun g => matchesForm g w)

theorem dispatchMask : ∀ g ∈ systemUserSys ++ systemSys,
    g.mask &&& 0xff000000#32 = 0xff000000#32 ∧
    g.value &&& 0xff000000#32 = 0xd5000000#32 := by decide +kernel

theorem dispatchByte (h : dispatchWord s = true) :
    ∃ w, cycleA64Word s = some w ∧ w &&& 0xff000000#32 = 0xd5000000#32 := by
  unfold dispatchWord at h
  cases obs : cycleA64Word s with
  | none => simp [obs] at h
  | some w =>
    rw [obs] at h
    obtain ⟨g, mem, matchG⟩ := List.any_eq_true.mp h
    obtain ⟨mask, val⟩ := dispatchMask _ mem
    have hit : w &&& g.mask = g.value := by
      simp only [matchesForm, Bool.and_eq_true, beq_iff_eq] at matchG
      exact matchG.1
    refine ⟨w, rfl, ?_⟩
    rw [← val, ← hit, BitVec.and_assoc, mask]

omit [SailReal.Laws real] in
theorem dispatchWord_of_reach (start : L1CycleStartPremises357S fullInventory inv s c acc)
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sys : d.form ∈ systemUserSys ∨ d.form ∈ systemSys) : dispatchWord s = true := by
  have H := l1CycleStart357S_toS3HypFullG start
  have obs := word_of_reach H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff
    H.ready.cfg.cycleReady.edesrZero reach
  have hm : matchesForm d.form w = true := by
    rcases form.2.2 with ⟨hd,_⟩ | ⟨_,_,_,_,_,_,_,_,hd,_⟩
    · have cl := classify_form hd
      unfold classifyForm at cl
      have yes := List.find?_some cl
      exact yes
    · have cl := classifyAbove_form hd
      unfold classifyFormAbove at cl
      have yes := List.find?_some cl
      simp only [Bool.and_eq_true] at yes
      exact yes.2
  unfold dispatchWord
  rw [obs]
  exact List.any_eq_true.mpr ⟨d.form, List.mem_append.mpr sys, hm⟩

theorem entryOutsideDispatch (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (outside : dispatchWord s = false) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t := by
  obtain ⟨res, host⟩ := dispatchCycle start cfg hc nz
  refine ⟨res.resolve_right ?_, host⟩
  rintro ⟨a,b,draw,word,v,dec,branch,reach,form,sys,bad⟩
  exact Bool.false_ne_true (outside.symm.trans (dispatchWord_of_reach start reach form sys))

theorem otherOutsideDispatch (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (outside : dispatchWord s = false)
    (other : Boundary.cycleSvcWord s = none) :
    projRegs t = projRegs s ∨
      (fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) ∨
      StructureEntry real fullInventory s t := by
  rcases (entryOutsideDispatch start cfg hc nz outside).1 with (⟨k, hk, eq, svc⟩ | fp) | str
  · rcases hk with rfl | rfl
    · exact .inl (by simpa using eq)
    exact ((svc rfl).2 other).elim
  · exact .inr (.inl fp.2)
  exact .inr (.inr str)

theorem flagsOutsideDispatch (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (outside : dispatchWord s = false) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t ∧
    ((projRegs t).fpStatus ≠ (projRegs s).fpStatus →
      Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧
      {projRegs t with fpStatus := (projRegs s).fpStatus} = projRegs s ∧
      ∃ mask : BitVec 64, mask ≠ 0#64 ∧ mask &&& ~~~0x9F#64 = 0#64 ∧
        (projRegs t).fpStatus = (projRegs s).fpStatus ||| mask) := by
  obtain ⟨h, pc⟩ := entryOutsideDispatch start cfg hc nz outside
  exact ⟨h, pc, entryStatusChanged h⟩

theorem observedCycle (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∨
      ∃ w, cycleA64Word s = some w ∧ w &&& 0xff000000#32 = 0xd5000000#32 ∧
        ∃ g ∈ systemUserSys ++ systemSys, matchesForm g w = true) ∧ EntryHostPC s t := by
  by_cases h : dispatchWord s = true
  · obtain ⟨w, obs, byte⟩ := dispatchByte h
    refine ⟨.inr ⟨w, obs, byte, ?_⟩, (dispatchCycle start cfg hc nz).2⟩
    unfold dispatchWord at h
    rw [obs] at h
    exact List.any_eq_true.mp h
  exact (entryOutsideDispatch start cfg hc nz (by simpa using h)).imp_left Or.inl

end CertiFFI.Card.Execution.Release.Export.Faults
