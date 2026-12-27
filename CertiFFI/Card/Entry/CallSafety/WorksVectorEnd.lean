/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksVector
public import CertiFFI.Card.Entry.CallSafety.WorksEnd

/-! `WorksVector` says that there is a run with this result. Here: every run without interruption ends with it. It follows from the claim alone, under
the same conditions, and nothing is proved again about the instructions. As in `WorksVector`, nothing is said about what V0 to V7, V16 to V31 and the
upper halves of V8 to V15 hold at the end, only that it is the same after every run from the same start. Nothing is said about interrupted calls. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry.CallSafety.Claim
open IsaWitness.Std
set_option autoImplicit false

/-- `Always` for functions that use vector registers. Vector instructions must be enabled at the start. At the end they still are, and the lower halves
of V8 to V15 are as before. -/
def AlwaysVector (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (fits : Nat → Prop) (Done : State → Prop) : Prop :=
  IsaWitness.Std.Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ steps t, fits steps ∧ SimdRecord.Log plan E scope steps s t ∧ t.regs._PC = E.ret ∧
      Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank t) ∧ IsaWitness.Std.Simd.Enabled t ∧ Done t ∧
      Only E steps s t ∧ Every E steps s t

theorem VectorEnded.always {steps : Option Nat} {plan : AccessPlan} {E : Env} {s : State} {scope : BitVec 64 → Prop} {Done : State → Prop}
    (h : VectorEnded steps plan E s scope Done) : AlwaysVector plan E s scope (fun n => ∀ m, steps = some m → n = m) Done := by
  intro enabled low lr
  obtain ⟨n, t, fits, log, ret, frame, after, done⟩ := h enabled low lr
  exact ⟨n, t, fits, log, ret, frame, after, done, only_of_path log.run.path ret, every_of_path log.run.path ret⟩

variable {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
  {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits} {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)}
  {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat} {maxStack : Nat}
  {steps : Option (State → Ins blocks → Rows arrays → Nat)}
  {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

/-- `EveryRun` for `WorksVector`: every run without interruption ends, with the result of the model. If the claim names the number of instructions, every
run has that number. -/
def EveryRunVector (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs →
    ∀ ys, Supply E s arrays ys → allowed s xs ys → (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (callAreas stack s xs ys) →
    AlwaysVector plan E s (InAreas (callAreas stack s xs ys)) (fun n => ∀ m, (steps.map fun k => k s xs ys) = some m → n = m)
      (EndsWith free18 kept answer results stack value s xs ys)

theorem WorksVector.always (h : WorksVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    EveryRunVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value :=
  fun plan E s loaded good det start ok xs given ys supply may lent apart =>
    VectorEnded.always (h plan E s loaded good det start ok xs given ys supply may lent apart)

theorem CertifiedVector.everyRun
    (h : CertifiedVector f reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value) :
    EveryRunVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := h.works.always

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
