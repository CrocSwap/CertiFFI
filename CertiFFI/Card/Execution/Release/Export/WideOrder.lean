/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SimdSingleFault
public import CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
public import CertiFFI.Card.Execution.Release.Export.CheckedTable
open IsaWitness.Release.Export.Faults (FaultOrder)
open IsaWitness.Release.Export.Faults.FaultOrder (call choice closed done fail write)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Memory.Lanes
open CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
open IsaWitness.Forms.Impl.Forms.LoadStore
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
namespace FaultOrder

theorem skip {ks : Regs → List Nat} {k : Prog} (h : FaultOrder k) : FaultOrder (.skip ks k) :=
  ⟨h.1, fun _ => h.2 _⟩

theorem eod (b : Bool) {p : Prog} (h : FaultOrder p) : FaultOrder (Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · exact closed.test (call (fun _ h => h) (fun _ => trivial) fun _ => h) h

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, FaultOrder (k a)) :
    FaultOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact closed.bump (skip (closed.test (call (fun _ h => h) (fun _ => trivial)
      (fun _ => peek h)) (peek h)))
  · exact peek h
theorem afterWrite {g fp} {k : Prog} (h : k.Calls [] ∧ k.Raises []) :
    FaultOrder (.setRegs g fp k) :=
  ⟨Or.inr h, fun _ => callArgs_faultArg_of_noTake (by simp) h.1 _⟩

theorem speQuiet : speTail.Calls [] ∧ speTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

theorem spe : FaultOrder speTail := closed.test write done

theorem ls64Guard {k : Prog} (h : FaultOrder k) : FaultOrder (ls64Check k) := by
  unfold ls64Check
  refine skip (peek fun p => ?_)
  split
  · exact choice fun _ => choice fun _ => choice fun _ =>
      call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done
  · exact h

theorem lsvGuard {k : Prog} (h : FaultOrder k) : FaultOrder (lsvCheck k) := by
  unfold lsvCheck
  refine skip (peek fun p => ?_)
  split
  · exact choice fun _ => choice fun _ => choice fun _ =>
      call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done
  · exact h

theorem lsoGuard {k : Prog} (h : FaultOrder k) : FaultOrder (lsoCheck k) := by
  unfold lsoCheck
  refine skip (peek fun p => ?_)
  split
  · split
    · exact fail
    · exact choice fun _ => choice fun _ => choice fun _ =>
      call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done
  · exact h

theorem wideDesc (op : MemOp) (tc : Bool) {k : AccessDescriptor → Prog}
    (h : ∀ a, FaultOrder (k a)) : FaultOrder (accLS64Prog op tc k) :=
  choice fun _ => skip (peek h)

theorem wideReadLoop (d : BitVec 512) (rt : BitVec 5) (i n : Nat) :
    let p := Impl.RangeTransfer.programFrom i n (ld64Lower d rt) () (fun _ => speTail)
    FaultOrder p ∧ p.Calls [] ∧ p.Raises [] := by
  induction n generalizing i with
  | zero => exact ⟨spe, speQuiet⟩
  | succ n ih =>
    have h := (ih (i + 1)).2
    exact ⟨closed.bump (skip (peek fun _ => afterWrite h)),
      .bump (.skip (.peek fun _ => .setRegs h.1)), .bump (.skip (.peek fun _ => .setRegs h.2))⟩

theorem wideRead (rn rt : BitVec 5) (tc : Bool) : FaultOrder (ld64Prog rn rt tc) := by
  unfold ld64Prog
  exact ls64Guard (closed.bump (closed.bump (wideDesc _ _ fun _ => base rn fun _ =>
    call (fun _ h => h) (fun _ => trivial) fun d => (wideReadLoop d rt 0 8).1)))

theorem wideStoreLoop (rt : BitVec 5) (i n : Nat) (d : BitVec 512) {k : BitVec 512 → Prog}
    (h : ∀ v, FaultOrder (k v)) :
    FaultOrder (Impl.RangeTransfer.programFrom i n (st64Lower rt) d k) := by
  induction n generalizing i d with
  | zero => exact h d
  | succ n ih => exact peek fun _ => closed.bump (skip (peek fun _ => ih (i + 1) _))

theorem wideStore (rn rt : BitVec 5) (tc : Bool) : FaultOrder (st64bProg rn rt tc) := by
  unfold st64bProg st64Prog
  exact ls64Guard (choice fun _ => closed.bump (closed.bump (wideDesc _ _ fun _ =>
    wideStoreLoop _ 0 8 _ fun _ => base rn fun _ =>
      call (fun _ h => h) (fun _ => trivial) fun _ => spe)))

theorem wideStatus (rs : BitVec 5) (st : BitVec 64) : FaultOrder (statusProg rs st) := by
  unfold statusProg
  split
  · exact spe
  · exact afterWrite speQuiet

theorem wideRet (rn rt rs : BitVec 5) (tc : Bool) : FaultOrder (stvProg rn rt rs tc) := by
  unfold stvProg
  exact lsvGuard (choice fun _ => closed.bump (closed.bump (wideDesc _ _ fun _ =>
    wideStoreLoop _ 0 8 _ fun _ => base rn fun _ =>
      call (fun _ h => h) (fun _ => trivial) (wideStatus rs))))

theorem wideAcc (rn rt rs : BitVec 5) (tc : Bool) : FaultOrder (stvoProg rn rt rs tc) := by
  unfold stvoProg
  exact lsoGuard (choice fun _ => closed.bump (choice fun _ => wideDesc _ _ fun _ =>
    peek fun _ => peek fun _ => closed.bump (skip (peek fun _ =>
      wideStoreLoop _ 1 7 _ fun _ => base rn fun _ =>
        call (fun _ h => h) (fun _ => trivial) (wideStatus rs)))))

end FaultOrder

theorem checkedWide : ∀ g ∈ formsWide, ∀ w : FormWitness g, fullInventory g = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    CertiFFI.Card.Execution.Release.Export.SimdSingleFault.extraCons Ld64b.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.SimdSingleFault.extraCons St64b.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.SimdSingleFault.extraCons St64bv.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.SimdSingleFault.extraCons St64bv0.data rfl ?_ <|
    fun _ h => nomatch h
  · refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases Ld64b.D Ld64b.form.seeIndex [] ?_
    intro b x
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.wideRead _ _ _))
      (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b IsaWitness.Release.Export.Faults.FaultOrder.fail)

  · refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases St64b.D St64b.form.seeIndex [] ?_
    intro b x
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.wideStore _ _ _))
      (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b IsaWitness.Release.Export.Faults.FaultOrder.fail)

  · refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases St64bv.D St64bv.form.seeIndex [] ?_
    intro b x
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.wideRet _ _ _ _))
      (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b IsaWitness.Release.Export.Faults.FaultOrder.fail)

  · refine CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases St64bv0.D St64bv0.form.seeIndex [] ?_
    intro b x
    exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.wideAcc _ _ _ _))
      (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eod b IsaWitness.Release.Export.Faults.FaultOrder.fail)

end CertiFFI.Card.Execution.Release.Export.Faults
