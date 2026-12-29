/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.SimdFinish

/-! The common claim for functions that use vector registers.

`Works` promises that the lower 128 bits of V0 to V31 are as before. A function that copies 16 bytes through a vector register breaks that, although
every C compiler may do it. `WorksVector` is `Works` with another promise about vector registers, word for word the same otherwise.
* The caller must supply that the processor may run vector instructions (`Simd.Enabled`): ordinary under Linux, false in most kernel code.
* Afterwards the lower 64 bits of V8 to V15 are as before (the C calling convention), and vector instructions are still enabled.
* Nothing is said about V0 to V7, V16 to V31 and the upper halves of V8 to V15. They can hold copies of the data that the function worked with, also of secret data.
* So nothing is said about a result in V0 either. A function that returns `double`, `float` or a vector must not use this claim: a wrong result would not be seen.
* Nothing is said about FPCR and FPSR. For example, a comparison of doubles where one is a NaN can set a bit in FPSR.
* As with `Works`, nothing is said about interrupted runs.
A function with `Works` has `WorksVector` too, if a computed check of its instructions says yes (`Works.vector`, `vectorsKept`). -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- With the return address in x30 and vector instructions enabled, there is a run without interruption that returns to it, and `Done` holds then.
With `some n` it has `n` instructions, with `none` the number is not named. -/
def VectorEnded (steps : Option Nat) (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (Done : State → Prop) : Prop :=
  IsaWitness.Std.Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ n t, (∀ m, steps = some m → n = m) ∧ SimdRecord.Log plan E scope n s t ∧ t.regs._PC = E.ret ∧
      Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank t) ∧ IsaWitness.Std.Simd.Enabled t ∧ Done t

/-- `Works` with the promise about vector registers that the C calling convention makes. -/
def WorksVector (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (steps : Option (State → Ins blocks → Rows arrays → Nat))
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
    (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    let n := stack s xs ys
    let all := ⟨true, below s n, n⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)
    (n ≠ 0 → StackGiven n E s) → ApartAll meet all →
    VectorEnded (steps.map fun k => k s xs ys) plan E s (InAreas all) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
        answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s all V ∧
        BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

/-- `Satisfiable` with one more condition: vector instructions are enabled in the example call. -/
def SatisfiableVector (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
    (meet : List (Nat × Nat × Meet)) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (maxStack : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins blocks) (ys : Rows arrays),
    let n := stack s xs ys
    let data := areas s blocks xs ++ arrayAreas s arrays ys
    IsaWitness.Std.Simd.Enabled s ∧
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ (∀ w ∈ inputs, w.ok s.regs.gpr) ∧ All E s blocks xs ∧ Supply E s arrays ys ∧ allowed s xs ys ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ n = maxStack ∧ (∀ a ∈ data, 0 < a.size) ∧
    ApartAll meet (⟨true, below s n, n⟩ :: data) ∧
    ApartAll (oneRoot blocks arrays) (⟨true, below s n, n⟩ :: data.map fun a => { a with written := true }) ∧
    Ordinary blocks arrays s xs ys

/-- `Certified` with the two vector forms in the place of `Satisfiable` and `Works`. Every other field is word for word the same. -/
structure CertifiedVector (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits)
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
  satisfiable : SatisfiableVector f reaches blocks arrays inputs meet allowed stack maxStack
  works : WorksVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
