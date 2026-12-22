/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TablePayload

/-! Assemble the 1320-cycle table scan using the generated label plan. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing
open CT0Route CT0Plan CT0LabelPlan CT0KernelEnv CT0ScIsZero CT0Caller
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtTableSelect CtTableSelectRoute IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

variable {c : Context} {P : State → Prop} {E : Region.Env} {b : Public}

structure Control (E : Region.Env) (c : Context) (P : State → Prop) : Prop where
  step : ∀ a k y n, Position a k y n → ∀ s, reached P a s →
    Region.At E (c.pc listing k) s ∧ ∃ t, UserCycle Rat fullInventory s t
  branch : ∀ i, i < 15 → ∀ s t, reached P (resume i+3) s → reached P (resume i+3) t →
    CT0Decode.flags s.regs = CT0Decode.flags t.regs
  child : ∀ i, i < 15 → ∀ s, reached P (start i+7) s →
    s.regs._PC = (c.child listing 21).pc CtGeCmov.listing 0
  done : ∀ s, reached P 1320 s → s.regs._PC = c.ret

/-- Machine and memory projections are supplied by the shared access layer.
The branch predicate is discharged from the scan invariant. -/
structure Access (E : Region.Env) (c : Context) (P : State → Prop) : Prop where
  det : OpStep.CodeDet E.code
  code : ∀ k, k < count → E.code (c.pc listing k) (words k)
  machine : ∀ a k y n, Position a k y n → ∀ s, reached P a s →
    ImageAt c.sec (c.pc listing) count (seeReset s) ∧ Setup c.r0 (seeReset s)
  view : ∀ a k y n, Position a k y n → k ≠ 25 → ∀ s, reached P a s →
    (CT0Decode.rule (labels.point (reached P) a k) (listing.op k)).view c E s

private theorem onlyBranch {a y n : Nat} (h : Position a 25 y n) :
    ∃ i, i < 15 ∧ a = resume i+3 := by
  generalize h25 : (25 : Nat) = k at h
  cases h with
  | branch i hi => exact ⟨i,hi,rfl⟩
  | _ => omega

private theorem atVisit (ctrl : Control E c P) (acc : Access E c P)
    {a k y n : Nat} (v : (path c).visit a k y n) :
    CT0Decode.Visit c listing k (labels.point (reached P) a k)
      (labels.after listing (reached P) a k y) := by
  have pos := position v
  constructor
  · intro s hs
    have atS := (ctrl.step a k y n pos s hs).1
    obtain ⟨image,setup⟩ := acc.machine a k y n pos s hs
    have zero : OpStep.Timed 0 E (c.pc listing k) (c.pc listing k) (fun _ => True) (fun _ => True) :=
      fun u hu h => ⟨u,.zero _,.refl _ _,hu,h⟩
    refine ⟨E,s,0,_,_,_,acc.det,zero,acc.code k ((path c).edge _ _ _ _ v).1,atS,
      trivial,image,.zero _,setup,fun _ => ?_⟩
    by_cases eq : k = 25
    · subst k
      obtain ⟨i,hi,rfl⟩ := onlyBranch pos
      change CT0Decode.Fixed (labels.point (reached P) (resume i+3) 25) s
      exact ⟨⟨s,hs⟩,fun t ht => ctrl.branch i hi s t hs ht⟩
    exact acc.view a k y n pos eq s hs
  · intro s hs
    obtain ⟨t,cyc⟩ := (ctrl.step a k y n pos s hs).2
    refine ⟨t,cyc,?_⟩
    unfold Labels.after
    split <;> exact reached_up (P := P) (k := a) hs cyc

abbrev Children (c : Context) (P : State → Prop) :=
  ∀ i, i < 15 → CT0Assembly.Certified (c.child listing 21) CtGeCmov.listing
    (labels.after listing (reached P) (start i+6) 21 22)
    (labels.point (reached P) (resume i) 22) 75

theorem callIndex : ∀ k : Fin 41, ordinary (listing.flow k.val) = false →
    k.val = 21 := by decide +kernel

theorem callPos {a k y n : Nat} (h : Position a k y n) (eq : k = 21) :
    let i := (a-21)/86
    i < 15 ∧ a = start i+6 ∧ y = 22 ∧ n = 75 := by
  cases h with
  | invoke i hi => have h : (start i+6-21)/86 = i := by unfold start; omega
                   rw [h]; exact ⟨hi,rfl,rfl,rfl⟩
  | _ => omega

def data (ctrl : Control E c P) (acc : Access E c P) (recov : Recovery c b P)
    (events : CT0Decode.Events) (children : Children c P) :
    Data labels (path c) (b.payload c P) where
  events := events
  dest := by
    rw [recov.holds,duration]
    exact ctrl.done
  visit := by
    rw [recov.holds]
    exact fun _ _ _ _ v => atVisit ctrl acc v
  child := by
    rw [recov.holds]
    intro a k y n v call
    have eq := callIndex ⟨k,((path c).edge _ _ _ _ v).1⟩ call
    change k = 21 at eq
    obtain ⟨hi,ha,hy,hn⟩ := callPos (position v) eq
    let i := (a-21)/86
    change i < 15 at hi
    rw [ha,hy,hn]
    subst k
    refine ⟨ctrl.child i hi,?_,children i hi⟩
    intro s hs
    exact (ctrl.step _ _ _ _ (.update i 0 hi (by decide)) s hs).1.1

def cert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (hc : c.base = Shared.base) (ctrl : Control E c P) (acc : Access E c P)
    (recov : Recovery c b P) (events : CT0Decode.Events) (children : Children c P) :
    CT0Assembly.Certified c listing (labels.point (reached P) 0 0)
      (labels.point (reached P) 1320 count) 1320 := by
  have x := atBase c hc (data ctrl acc recov events children)
  rw [recov.holds,duration] at x
  exact x

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
