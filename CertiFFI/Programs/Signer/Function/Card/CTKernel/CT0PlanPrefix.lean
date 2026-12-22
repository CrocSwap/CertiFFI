/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanPayload

/-! Reuse timed prefixes to discharge single-run visit facts. Consecutive
prefixes may have different postconditions. Determinism identifies the state
before the last cycle, without cancelling a memory frame across a prefix. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Plan
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.OpStep (Timed)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CT0Route CT0Decode CT0KernelEnv CT0ScIsZero CT0Caller
set_option autoImplicit false

abbrev Trace := RunG (UserCycle Rat fullInventory)

variable {a u v : State} {n : Nat}

/-- Only the last user cycle is needed, not the difference of two frame claims. -/
theorem lastCycle (prefixRun : Trace n a u) (longer : Trace (n+1) a v) :
    UserCycle Rat fullInventory u v := by
  induction prefixRun with
  | zero =>
    cases longer with
    | succ e tail =>
      cases tail
      exact e
  | succ e _ ih =>
    cases longer with
    | succ e' tail =>
      cases userCycle_det e e'
      exact ih tail

variable {c : Context} {t : Listing.Text} {k : Nat} {p q : Point}

/-- The initial state can be the start of a block or the original invocation.
Both timed certificates refer to that same state. -/
structure Prefixes (c : Context) (t : Listing.Text) (k : Nat) (p q : Point) : Prop where
  atState : ∀ s, p.holds s →
    ∃ (E : Region.Env) (a : State) (n : Nat) (entry next : BitVec 64) (P Q R : State → Prop),
      OpStep.CodeDet E.code ∧ Timed n E entry (c.pc t k) P Q ∧ Timed (n+1) E entry next P R ∧
      E.code (c.pc t k) (t.words k) ∧ Region.At E entry a ∧ P a ∧
      ImageAt c.sec (c.pc t) t.count (seeReset a) ∧ Trace n a s ∧ Setup c.r0 (seeReset s) ∧
      (Q s → (rule p (t.op k)).view c E s) ∧
      ∀ v, Trace (n+1) a v → Region.At E next v → R v → q.holds v

theorem Prefixes.advance (h : Prefixes c t k p q) (s : State) (hs : p.holds s) :
    ∃ v, UserCycle Rat fullInventory s v ∧ q.holds v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,body,_,start,init,_,run,_,_,post⟩ := h.atState s hs
  obtain ⟨v,steps,_,atV,hv⟩ := body _ start init
  exact ⟨v,lastCycle run steps,post _ steps atV hv⟩

theorem Prefixes.toVisit (h : Prefixes c t k p q) : Visit c t k p q := by
  refine ⟨?_,h.advance⟩
  intro s hs
  obtain ⟨E,a,n,entry,_,P,Q,_,det,body,_,code,start,init,img,run,setup,view,_⟩ := h.atState s hs
  exact ⟨E,a,n,entry,P,Q,det,body,code,start,init,img,run,setup,view⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Plan
end
