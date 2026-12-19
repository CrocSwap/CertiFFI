/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.FaultCases
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5CP4

/-! # User L2 (M9) Lift FP exit projections through control, access and decode wrappers. -/

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Cycle.Proof.User.Syndrome (FormExitFP)
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

def AccessExit (W : Footprint) (x : State) (p : Prog) : Prop :=
  ∀ G, p.CallArgs @ErrorCallQ G → ∀ t, G t.regs → ExecInvP W x t → FormExitFP p x t

/-- The three primitive trap routes used by FP decode and access guards. -/
structure TrapProjection : Prop where
  direct : DirectEntryProjection
  fp : ∀ (t : State) (el : BitVec 2), CycleExecReady t → ExecFrame t.regs →
    PartTakenQ t (.exc (.fpAccessTrap el)) →
    ∃ u, (Call.exc (.fpAccessTrap el)).run t = .error (.User (.Error_ExceptionTaken ())) u ∧
      CycleEpilogueReady u ∧ projRegs u = projRegs t
  bti : ∀ t : State, CycleExecReady t → ExecFrame t.regs →
    ∃ u, (Call.exc (.branchTargetException (pcBits t))).run t =
      .error (.User (.Error_ExceptionTaken ())) u ∧ CycleEpilogueReady u ∧ projRegs u = projRegs t

namespace AccessExit
variable {W : Footprint} {x : State}

theorem undefined : AccessExit W x (.raise fun _ => .Error_Undefined ()) := by
  intro G _ t _ _ u
  exact ⟨fun e he _ _ => by cases he; rfl, fun he => by cases he⟩

theorem write {g fp} : AccessExit W x (.setRegs g fp .done) := by
  intro G _ t _ _ u
  exact ⟨fun e he => (by cases he), fun he => by cases he⟩

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, AccessExit W x (k v)) :
    AccessExit W x (.peek f k) := by
  intro G hG t hg hi u
  exact h (f t.regs) _ (hG (f t.regs)) t ⟨hg, rfl⟩ hi u

private theorem trap {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ t, ErrorCallQ t (c t) → ExecInvP W x t →
      ∃ u, (c t).run t = .error (.User (.Error_ExceptionTaken ())) u ∧
        CycleEpilogueReady u ∧ projRegs u = projRegs t) : AccessExit W x (.call c k) := by
  intro G args t hg hi u
  obtain ⟨v, eq, ep, proj⟩ := h t (args.1 t hg) hi
  have run : (Prog.call c k).run t = .error (.User (.Error_ExceptionTaken ())) v := by
    change EStateM.bind (c t).run (fun a => (k a).run) t = _
    rw [EStateM.bind, eq]
  rw [run]
  constructor
  · intro e he bad
    cases he
    contradiction
  · intro he _
    cases he
    exact ⟨ep, .inl proj⟩

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

private theorem bumpInv {t : State} (site : Nat) (hi : ExecInvP W x t) :
    ExecInvP W x (bumpState site t) :=
  ⟨execInvW_of_sameRegs_takenInv' hi.1 rfl
    (takenInv_congr' rfl rfl hi.1.1.1.2.2.2.2.2), hi.2⟩

theorem closed : ControlClosed (AccessExit W x) where
  test {c a b} ha hb := by
    intro G hG t hg hi u
    rw [run_test_l2]
    cases hc : c t
    · exact hb _ hG.2 t ⟨hg, t, rfl, hc⟩ hi u
    · exact ha _ hG.1 t ⟨hg, t, rfl, hc⟩ hi u
  bump {site k} hk := by
    intro G hG t hg hi u
    obtain ⟨bad, taken⟩ := hk G hG (bumpState site t) hg (bumpInv site hi) u
    exact ⟨fun e he h hw => bad e he h hw, fun he => taken he⟩

theorem choice {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} (hd : d.Safe)
    (h : ∀ v, AccessExit W x (k v)) : AccessExit W x (.choose site d k) := by
  intro G hG t hg hi u
  obtain ⟨v, hv⟩ := undef_pure_l2 d hd (nextLabel site t) (bumpState site t)
  obtain ⟨bad, taken⟩ := h v G (hG v) (bumpState site t) hg (bumpInv site hi) u
  rw [run_choose_l2, EStateM.bind, hv]
  exact ⟨fun e he hk hw => bad e he hk hw, fun he => taken he⟩

theorem writeV {n : Nat} (i : Fin 32) (v : Regs → BitVec n) :
    AccessExit W x (Impl.SimdReg.writeV i v) :=
  closed.test (lengthSetup closed true (askEnabled closed fun _ => choice trivial fun _ => write))
    (lengthSetup closed false (askEnabled closed fun _ => choice trivial fun _ => write))

theorem eodW (tr : TrapProjection) (b : Bool) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · exact closed.test (trap fun t _ hi => tr.bti t hi.1.1.1.1 hi.1.1.1.2.1) h

theorem checkFpen (tr : TrapProjection) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (Impl.SimdAccess.checkFpen p) :=
  Kit.Raises.Facts.checkFpen closed h (fun el => trap fun t hq hi =>
    tr.fp t el hi.1.1.1.1 hi.1.1.1.2.1 (hq.2.1 trivial)) undefined

theorem checkAdvSimd (tr : TrapProjection) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (Impl.SimdAccess.checkAdvSimd p) := by
  apply checkFpen tr
  apply Kit.Raises.Facts.checkStreaming closed h
  apply Kit.Raises.Facts.streamingTrap closed
  intro el
  unfold Impl.SimdAccess.enterStreamingTrap
  refine choice ?_ fun _ => choice ?_ fun _ => choice trivial fun _ => trap ?_
  · intro _ _; exact ⟨_, rfl⟩
  · intro _ _; exact ⟨_, rfl⟩
  · exact fun t hq hi => tr.direct t el _ hi.1.1.1.1 hi.1.1.1.2.1 (hq.2.1 trivial)

end AccessExit
end CertiFFI.Card.Execution.Release.Export.Access
