/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd
public import CertiFFI.Card.Entry.CallSafety.WorksVectorOf

/-! The claim for functions that use vector registers and sign their return address: `WorksVector` with the two conditions of `Claim.CanSign`.

What it does not say: V0 to V7, V16 to V31 and the upper halves of V8 to V15 may keep data, also secret data. Nothing is said about a result in V0, so a
function that returns `double`, `float` or a vector must not use this claim. Nothing is said about the signing key afterwards, about a failed check of the
return address, or about interrupted runs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- `WorksVector` with `Claim.CanSign` at entry, just as in `WorksSigned`. The conclusion is unchanged. -/
def WorksVectorSigned (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| Claim.CanSign s →
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    VectorEnded (steps.map fun k => k s xs ys) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

/-- `SatisfiableVector` with `Claim.CanSign` required of the same witness. -/
def SatisfiableVectorSigned (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays),
    let n := stack s xs ys
    let data := areas s blocks xs ++ arrayAreas s arrays ys
    Claim.CanSign s ∧ IsaWitness.Std.Simd.Enabled s ∧
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ Supply E s arrays ys ∧ allowed s xs ys ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧ (∀ a ∈ data, 0 < a.size) ∧
    ApartAll meet (⟨true, below s n, n⟩ :: data) ∧
    ApartAll (oneRoot blocks arrays) (⟨true, below s n, n⟩ :: data.map fun a => { a with written := true }) ∧
    Ordinary blocks arrays s xs ys

/-- `CertifiedVector` with only `satisfiable` and `works` replaced by their signed forms. -/
structure CertifiedVectorSigned (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) (anyOf : List (Slice × Ranges))
    (shifts : List (Root × Nat × Nat))
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop where
  sound : Works.headerSound blocks arrays inputs meet kept answer results maxStack = true
  aligned : (alignedFor arrays f && reaches.all Code.aligned) = true
  bounded : ∀ (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays), (∀ w ∈ inputs, w.ok s.regs.gpr) → All E s blocks xs →
    Supply E s arrays ys → allowed s xs ys → stack s xs ys ≤ maxStack ∧ stack s xs ys % 16 = 0
  named : ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) → value s = value t ∧ allowed s = allowed t ∧ stack s = stack t ∧
    steps.map (fun k => k s) = steps.map (fun k => k t)
  told : answer.untold = anyOf
  shiftsTold : shifted blocks arrays = shifts
  satisfiable : SatisfiableVectorSigned f reaches blocks arrays inputs meet allowed stack maxStack
  works : WorksVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value


open SimdRecord
variable {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
  {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits} {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)}
  {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat} {maxStack : Nat}
  {steps : Option (State → Ins blocks → Rows arrays → Nat)}
  {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

/-- A vector claim valid at every entry also holds when signing is possible. -/
theorem WorksVector.signed (h : WorksVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    WorksVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value :=
  fun plan E s loaded good det start _ => h plan E s loaded good det start

/-- As in `Works.vector`, the computed check must pass even for the signing instructions.
In particular this does not admit PACIASP or AUTIASP. -/
theorem WorksSigned.vector
    (h : WorksSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (ok : vectorsKept (f :: reaches) = true) :
    WorksVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := by
  intro plan E s loaded good det enter sign numbers xs given ys supply allow n all lent sep enabled low link
  have run := h (onlyIn (f :: reaches) plan) E s (loaded_onlyIn loaded) good det enter sign numbers xs given ys supply allow lent sep
  have done : ∀ {m : Nat} {t : State}, Run E m s t → Recorded (onlyIn (f :: reaches) plan) E (InAreas all) m s t →
      SimdRecord.Log plan E (InAreas all) m s t ∧ Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank t) ∧ IsaWitness.Std.Simd.Enabled t := by
    intro m t go log
    refine ⟨.ofScalar go (recorded_wider log), ?_, enabledRecorded log (kept_onlyIn loaded ok) enabled⟩
    have same : IsaWitness.Std.Simd.bank t = IsaWitness.Std.Simd.bank s := funext go.vec
    rw [same]
    exact .refl _
  cases steps with
  | none =>
    obtain ⟨m, t, go, log, stop, post⟩ := run low link
    obtain ⟨a, b, c⟩ := done go log
    exact ⟨m, t, (fun _ e => nomatch e), a, stop, b, c, post⟩
  | some k =>
    obtain ⟨t, go, log, stop, post⟩ := run low link
    obtain ⟨a, b, c⟩ := done go log
    exact ⟨_, t, (fun _ e => Option.some.inj e), a, stop, b, c, post⟩

/-- `EveryRunVector` with the same signing condition as `WorksVectorSigned`. -/
def EveryRunVectorSigned (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| Claim.CanSign s → (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs →
    ∀ ys, Supply E s arrays ys → allowed s xs ys → (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (callAreas stack s xs ys) →
    AlwaysVector plan E s (InAreas (callAreas stack s xs ys)) (fun n => ∀ m, (steps.map fun k => k s xs ys) = some m → n = m)
      (EndsWith free18 kept answer results stack value s xs ys)

theorem WorksVectorSigned.always (h : WorksVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    EveryRunVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value :=
  fun plan E s loaded good det start sign ok xs given ys supply may lent apart =>
    VectorEnded.always (h plan E s loaded good det start sign ok xs given ys supply may lent apart)

theorem CertifiedVectorSigned.everyRun
    (h : CertifiedVectorSigned f reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack steps value) :
    EveryRunVectorSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := h.works.always

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
