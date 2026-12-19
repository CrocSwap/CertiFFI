/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Memory.Lanes.Supervisor
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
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

open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open CertiFFI.Card.Execution.Release.Export.Host CertiFFI.Card.Execution.Release.Export.SystemCases
open IsaWitness.Forms.Impl
namespace Supervisor

theorem bti (s : State) (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (it : Register.ShouldAdvanceIT.get s.regs = false) (va : BitVec 52) :
    ∃ t, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Result s t := by
  have hB : IsaWitness.ModelIface.Step.UserBti.Facts := inferInstance
  have hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts :=
    inferInstance
  have hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts := inferInstance
  have user := ready.1.user
  obtain ⟨el, rec, entry, t, lvl, ty, same, ctx, quiet, take, run, ht, hr, _, _, spe, ss⟩ :=
    hB.bti_take va s ready frame.1.1 frame.1.2.1 frame.2 it
  have receipt := hRT.receipt_transport_nil el rec s.regs._PC 0 lvl s entry t
    user.aarch64 same.1 same.2.1 same.2.2.1 hr
  have he : ExceptionOutcomeFrom [] .otherSync s t := by
    exact ⟨el, rec, s.regs._PC, 0, lvl.elim .inl (fun h => .inr (.inl h)),
      by rw [ty]; rfl, ht, receipt, fun h => by rw [ty] at h; cases h⟩
  have saved : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC := by
    obtain ⟨_, _, _, ret, _⟩ := hr
    rw [ht, ret]
  have proj := projRegs_of_retryEntry user.el0 user.aarch64 he rfl
    (fun i => by rw [hV.low el rec s.regs._PC 0 entry ctx quiet _ t take i, same.1]) saved
  exact ⟨t,run,⟨spe,ss⟩,.inl proj⟩

theorem program {real : Type} [SailReal real] {s x : State}
    (h : ExecW x s)
    (cs : Case Forms.System.Svc.Fields) (hc : cs ∈ Forms.System.Svc.data.cases)
    (fields : Forms.System.Svc.Fields) :
    ∃ t, (cs.prog real fields).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Result s t := by
  have hU : IsaWitness.ModelIface.Step.S3Undef.Facts := inferInstance
  let v : State := {s with regs := Register.SEE.set Forms.System.Svc.form.seeIndex s.regs}
  have ready : CycleExecReady v := hU.see_ready _ h.1
  have frame : ExecFrame v.regs := h.2.1
  have body := body fields v ready frame
  change cs ∈ [_, _] at hc
  rcases List.mem_cons.mp hc with rfl | rest
  · exact body
  have eq := List.mem_singleton.mp rest
  subst cs
  change ∃ t, (if btiFault v then AArch64_BranchTargetException (pcBits v) >>=
      fun _ => (Forms.System.Svc.program.prog fields).run
    else (Forms.System.Svc.program.prog fields).run) v =
        .error (.User (.Error_ExceptionTaken ())) t ∧ Result s t
  split
  · obtain ⟨t, run, post⟩ := bti v ready frame h.2.2.2.1 (pcBits v)
    exact ⟨t, by simp only [bind, EStateM.bind, run], post⟩
  · exact body

theorem canonical {real : Type} [SailReal real] {s x : State}
    (h : ExecW x s) {op : Form} (mem : op ∈ systemSupervisor)
    {wit : FormWitness op} (canon : fullInventory op = some wit)
    (cs : Case wit.spec.Fields) (hc : cs ∈ wit.spec.cases) (fields : wit.spec.Fields) :
    ∃ t, (cs.prog real fields).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Result s t := by
  have eq := List.mem_singleton.mp mem
  subst op
  have table : fullInstance.data svcForm = some Forms.System.Svc.data := rfl
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at canon
  split at canon
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans table)
    cases Option.some.inj canon
    exact program (real := real) h cs hc fields
  · contradiction

end Supervisor

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem supervisorCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemSupervisor) : CaseExit s w d.form (cs.prog real d.fields) x r := by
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
  have svc : IsSvcWord w = true := by
    rw [List.mem_singleton.mp h] at hm
    simp only [matchesForm,Bool.and_eq_true] at hm
    exact hm.1
  have hw : Boundary.cycleSvcWord s ≠ none := by
    simp [Boundary.cycleSvcWord,obs,svc]
  have init := (formGapCtx H reach form).2
  obtain ⟨t,run,ep,post⟩ := Supervisor.canonical (real := real) init.1.1.1 h
    (H.invCanon _ _ d.inInv) cs form.1 d.fields
  intro u
  rw [run]
  constructor
  · intro e he hk; cases he; contradiction
  · intro he _; cases he
    refine ⟨ep, ?_⟩
    rcases post with eq | ⟨ec,pc⟩
    · exact .inl eq
    exact .inr (.inl ⟨hw,ec,pc⟩)

end CertiFFI.Card.Execution.Memory.Lanes
