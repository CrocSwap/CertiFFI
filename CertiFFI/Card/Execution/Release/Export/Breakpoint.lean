/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.GuardedSystem
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open CertiFFI.Card.Execution.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open CertiFFI.Card.Execution.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Forms.Impl.Forms.System CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
open ProfileOrder
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3CallSub

private theorem undefined_projection_run {W : Footprint} {Is Iw : State → Prop}
    (hi : ExecInvP W x r) :
    RunOK2 Is Iw (TakenRegs x) ((Call.exc .undefinedFault).run r) := by
  have hw := hi.1.1.1
  have user := hw.1.1.user
  have frame := hw.2.1
  obtain ⟨el, rec, entry, u, targets, _, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.undef_take r hw.1 frame.1.1 frame.1.2.1
  have he : el = EL1 ∨ el = EL2 ∨ el = EL3 := targets.imp_right Or.inl
  have hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts := inferInstance
  refine Syndrome.runOK2P_of_taken run fun _ => ⟨⟨spe, ss⟩, Eq.trans ?_ (projRegs_of_execInvP hi)⟩
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id hr
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := u.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := r.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1]; exact user.el0) (by rw [same.1]; exact user.aarch64) he ht hr kept
    (hV.low el rec _ _ entry ctx quiet _ u take)
  rw [eq, IsaWitness.Cycle.Proof.User.projRegs_congr same.1,
    IsaWitness.Cycle.Proof.User.projRegs_pc_el0 user.el0]

private theorem breakpoint_projection {W : Footprint} {Is Iw : State → Prop}
    (hi : ExecInvP W x r) (imm : BitVec 16) :
    RunOK2 Is Iw (TakenRegs x) ((Call.exc (.softwareBreakpoint imm)).run r) := by
  have hw := hi.1.1.1
  have user := hw.1.1.user
  obtain ⟨next, mid, ⟨rec, kind, pa, step⟩, same, run⟩ :=
    swBrk_handoff imm r user.el0 user.noAArch32Above user.aa64el0
  let el := if el2At r.regs && (hcrTge r.regs ||
      (_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get r.regs) == 1#1)) then EL2 else EL1
  have target : el = EL1 ∨ (el = EL2 ∧ el2At r.regs = true) ∨ el = EL3 := by
    unfold el
    split
    · rename_i on
      exact .inr (.inl ⟨rfl, (Bool.and_eq_true_iff.mp on).1⟩)
    exact .inl rfl
  obtain ⟨u, taken, ep, eq⟩ := CertiFFI.Card.Execution.Release.Export.Access.guardEntry hw.1 hw.2.1 same target
    (by rw [kind, IsaWitness.Std.Exception.entryLivenessKind_iff]; simp) pa
  have trap : (Call.exc (.softwareBreakpoint imm)).run r =
      .error (.User (.Error_ExceptionTaken ())) u := run.trans (by rw [step]; exact taken)
  exact Syndrome.runOK2P_of_taken trap fun _ => ⟨ep, eq.trans (projRegs_of_execInvP hi)⟩

theorem undefinedErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.undefinedFault, .softwareBreakpoint] r @term := by
  intro α a u hk hi _
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e =>
    cases e with
    | undefinedFault =>
      exact ⟨fun _ => undefined_projection_run hi, fun _ => undefined_projection_run hi⟩
    | softwareBreakpoint imm =>
      exact ⟨fun _ => breakpoint_projection hi imm, fun _ => breakpoint_projection hi imm⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem checkedBrk : CheckedProfile fullInventory [Brk.form] := by
  refine profileCons Brk.data rfl ⟨by decide +kernel, by decide,
    eodCases Brk.body _ [] ?_⟩ CheckedProfile.nil
  intro b v
  have h : ProfileOrder ((callBody Brk.operation).prog v) := call (fun _ h => h) fun _ => done
  cases b
  · exact h
  exact Syndrome.errorQuiet_markCompatible h

theorem brkExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form = Brk.form) : Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have kinds : ∀ g ∈ [Brk.form],
      ((fullInventory g).map fun w => w.effects.calls.all
        ([CallKind.undefinedFault, .softwareBreakpoint].contains ·)) =
        some true := by decide +kernel
  have ks := kinds _ (List.mem_singleton.mpr h)
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have checked := faultOrder_of_checkedProfile checkedBrk _ (List.mem_singleton.mpr h) _ canon
  obtain ⟨quiet, arg⟩ := checked.2.2 cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, quiet,
      fun a u hk => undefinedErrorCalls _ _ _ a u (ks _ (List.mem_filter.mp hk).1)⟩)

theorem candidateExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemCensusCandidates) :
    Syndrome.ExactFormExit (cs.prog real d.fields) x r := by
  have split : ∀ g ∈ systemCensusCandidates,
      g ∈ systemStatic ∨ g ∈ hintTable ∨ g ∈ guardedForms ∨ g = Brk.form := by decide +kernel
  rcases split _ h with st | hint | guard | brk
  · exact systemStaticExit start reach form st
  · exact hintExit start reach form hint
  · exact guardedExit start reach form guard
  exact brkExit start reach form brk

end CertiFFI.Card.Execution.Release.Export.Faults
