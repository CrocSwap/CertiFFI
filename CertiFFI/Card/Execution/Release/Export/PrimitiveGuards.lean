/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.GuardActual
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.Release.Export.UserSpAlignProjection
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti

public noncomputable section
open IsaWitness.Release.Export.Access (AccessExit)
open IsaWitness.Release.Export.Faults (ErrorCallQ availableEL2 simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
open IsaWitness.Cycle.Proof.User.Faults
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.S3CallSub CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open CertiFFI.Card.Execution.Proof.Faults IsaWitness.Release.Instruction.Syndrome
namespace CertiFFI.Card.Execution.Release.Export.Primitive
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

theorem guards {W : Footprint} {x : State} {p : Prog} (h : AccessExit W x p) :
    (∀ b, AccessExit W x (IsaWitness.Forms.Impl.EodCases.eodW b p)) ∧
    AccessExit W x (IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p) :=
  ⟨fun b => CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW trapProjection b h, checkAdvSimd_actual h⟩

private theorem system {s : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (el : BitVec 2) (ec : Int) (scope : PartTakenQ s (.exc (.systemAccessTrap el ec))) :
    ∃ t, (Call.exc (.systemAccessTrap el ec)).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  have facts : (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧
      (el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3) := by
    rcases scope with ⟨kind, one | two⟩ | (bad | ⟨three, seven, _⟩)
    · exact ⟨kind, .inl one⟩
    · exact ⟨kind, .inr (.inl two)⟩
    · cases bad
    · exact ⟨.inr (.inl seven), .inr (.inr three)⟩
  have nz : el ≠ EL0 := by rcases facts.2 with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL s.regs el = true := by
    rcases facts.2 with rfl | ⟨rfl, en⟩ | rfl
    · rfl
    · exact availableEL2 en
    · exact ready.2.2.1
  have user := ready.1.user
  obtain ⟨next, mid, ⟨rec, k, pa, step⟩, same, run⟩ :=
    sysTrap0724_handoff el ec s user.el0 nz avail user.aarch64 user.aa64el0 facts.1
  have kind : EntryLivenessKind rec.exceptype := by
    rcases k with k | k | k <;> rw [k, IsaWitness.Std.Exception.entryLivenessKind_iff] <;> simp
  obtain ⟨t, taken, ep, eq⟩ := guardEntry ready frame same facts.2 kind pa
  exact ⟨t, run.trans (by rw [step]; exact taken), ep, eq⟩

theorem exceptionCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.branchTargetException, .spAlignmentFault, .alignmentAbort,
      .fpAccessTrap, .systemAccessTrap] r @PartTakenTerm := by
  intro α a s hk hi ha
  have scope := ha.scope
  cases a with
  | exc e =>
    cases e with
    | branchTargetException va =>
      exact ⟨fun _ => Syndrome.btiCall_projection hi va, fun h => absurd h (by simp [PartTakenTerm])⟩
    | spAlignmentFault =>
      exact ⟨fun _ => spAlignmentFault_projection hi, fun _ => spAlignmentFault_projection hi⟩
    | alignmentAbort va acc =>
      have q : PartTakenQ s (.exc (.alignmentAbort va acc)) := scope
      rcases q with ⟨ls, data⟩ | (bad | bad)
      · exact ⟨fun _ => alignmentAbort_projection hi va acc ls data,
          fun _ => alignmentAbort_projection hi va acc ls data⟩
      · cases bad
      · cases bad
    | fpAccessTrap el =>
      obtain ⟨t, run, ep, eq⟩ := trapProjection.fp s el hi.1.1.1.1 hi.1.1.1.2.1 scope
      have h : TakenRegs r t := fun _ => ⟨ep, eq.trans (projRegs_of_execInvP hi)⟩
      exact ⟨fun _ => Syndrome.runOK2P_of_taken run h, fun _ => Syndrome.runOK2P_of_taken run h⟩
    | systemAccessTrap el ec =>
      obtain ⟨t, run, ep, eq⟩ := system hi.1.1.1.1 hi.1.1.1.2.1 el ec scope
      have h : TakenRegs r t := fun _ => ⟨ep, eq.trans (projRegs_of_execInvP hi)⟩
      exact ⟨fun _ => Syndrome.runOK2P_of_taken run h, fun _ => Syndrome.runOK2P_of_taken run h⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

open IsaWitness.Std.Cycle.Proof.S3V2Surge

theorem simpleCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W simpleKinds r @PartTakenTerm := by
  intro α a s hk hi ha
  have retain {t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) :
      ExecInvP W r t :=
    ⟨execInvW_of_sameRegs_takenInv' hi.1 hr (takenInv_congr' hm ht hi.1.1.1.2.2.2.2.2),
      by rw [hr]; exact hi.2⟩
  by_cases special : a.kind ∈ [CallKind.branchTargetException, .spAlignmentFault, .alignmentAbort,
      .fpAccessTrap, .systemAccessTrap]
  · exact exceptionCalls W r a s special hi ha
  have left : a.kind ∈ [CallKind.barrier, .barrierExt, .query] := by
    generalize a.kind = k at hk special ⊢
    cases k <;> simp [simpleKinds] at hk special ⊢
  clear special hk
  cases a with
  | query q =>
    have user := hi.1.1.1.1.1.user
    have pre : LdstKit.BigEnd.bigEndPre s.regs → q.pre s.regs := ha.scope
    obtain ⟨v, t, run, hr, hm, ht, _⟩ :=
      q.declared.1 s (pre ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩)
    simp only [Call.run, run, RunOK2]
    exact ⟨fun _ => retain hr hm ht, fun _ => trivial⟩
  | barrier b => exact ⟨fun _ => retain rfl rfl rfl, fun _ => trivial⟩
  | barrierExt b => exact ⟨fun _ => retain rfl rfl rfl, fun _ => trivial⟩
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at left
  | sys op => cases op <;> simp [Call.kind] at left
  | userSys op => cases op <;> simp [Call.kind] at left
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at left
  | _ => simp [Call.kind] at left

theorem btiCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.branchTargetException] r @PartTakenTerm := by
  intro α a s hk
  exact exceptionCalls W r a s (by simp [List.mem_singleton.mp hk])

theorem alignCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.spAlignmentFault, .alignmentAbort] r @PartTakenTerm := by
  intro α a s hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact exceptionCalls W r a s (by rcases hk with h | h <;> simp [h])

theorem accessCalls (W : Footprint) (r : State) :
    ErrorCalls @ErrorCallQ W [.fpAccessTrap, .systemAccessTrap] r @PartTakenTerm := by
  intro α a s hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact exceptionCalls W r a s (by rcases hk with h | h <;> simp [h])

end CertiFFI.Card.Execution.Release.Export.Primitive
