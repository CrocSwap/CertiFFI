/- SPDX-License-Identifier: Apache-2.0 -/
/- Its own module: acceptance imports it next to Claim for every caller. -/
module
public import CertiFFI.Card.Entry.CallSafety.Claim

/-! What a certificate says about a function that reads one array and calls other functions. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Like `Array`, for a function that calls others on some or all of its paths. `frame` bytes below the stack
pointer are lent: this function and the functions below it use them together. They lie apart from the array.
Afterwards they can hold anything, also numbers that the callees worked with. The rest of the memory is as before.
The code of every function that it `reaches` must be loaded, too. `steps` counts the instructions of all of them; the
callees do not appear in the result: `value` is the model of this function alone. The stack conditions hold for every
input, also on a path without a call. Not for recursion. Which functions `reaches` lists, at which addresses, and
`kept` (at most 18) this definition does not fix: acceptance takes `reaches` from the call graph of the
program file and bounds `kept`. -/
def ArrayCalls (size : Nat) (f : Code) (reaches : List Code) (ptr : Nat) (ends : Bool)
    (bound bits kept result frame : Nat) (steps : State → List (BitVec (size * 8)) → Nat)
    (value : State → List (BitVec (size * 8)) → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
    ∀ xs : List (BitVec (size * 8)), Elements size ptr ends bound s xs →
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 frame
    ByteBudget E s bottom frame →
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Versions.Apart bottom frame (arg 64 s ptr) (size * xs.length) →
    Returns plan E s (fun p => IsaWitness.Release.Export.KitMem.InFootX bottom frame p ∨ bytes (arg 64 s ptr) (size * xs.length) p)
      (steps s xs) fun t =>
        ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
          Versions.Effect (memory s) V bottom frame ∧ reg bits g result = value s xs

/-- One start state meets every premise of `ArrayCalls`, with an array of at least one element: the claim is not
empty. Acceptance demands a proof (`satisfiable` of the example `oneCase`). Its TYPE is built from the request by
accept.lean, never by the generator, which could leave a premise out: the code of the function at the address that was
compared with the program file, the codes of the functions that it `reaches`, and `size`, `ptr`, `ends`, `bound` and
`frame` of the certify line. The premises are those of `ArrayCalls`, in its order after those of `Called` and
`Returns`. `frame ≤ SP ≤ 2^55` is one of them, so a proof also bounds the frame (`frame_low`). -/
def ArrayCalls.Satisfiable (size : Nat) (f : Code) (reaches : List Code) (ptr : Nat) (ends : Bool)
    (bound frame : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : List (BitVec (size * 8))),
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧
    E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧
    Elements size ptr ends bound s xs ∧ 0 < xs.length ∧
    ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 frame) frame ∧
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) ∧
    Versions.Apart (s.regs.SP_EL0 - BitVec.ofNat 64 frame) frame (arg 64 s ptr) (size * xs.length)

/-- A claim that can be met lends at most 2^55 bytes. -/
theorem ArrayCalls.Satisfiable.frame_low {size : Nat} {f : Code} {reaches : List Code} {ptr : Nat} {ends : Bool}
    {bound frame : Nat} (h : ArrayCalls.Satisfiable size f reaches ptr ends bound frame) : frame ≤ 2^55 :=
  match h with
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, room, _⟩ => Nat.le_trans room.1 room.2.1

/-! The same for a caller without an array. They stand here, not in `Claim`, so that `Claim` stays as it is. -/

/-- One start state meets every premise of `Calls`: the claim is not empty. Acceptance demands a proof (`satisfiable`
of the example `scalarCase`). Its TYPE is built from the request by accept.lean, never by the generator, which could
leave a premise out: the code of the function at the address that was compared with the program file, the codes of
the functions that it `reaches`, and `frame` of the certify line. The premises are those of `Called`, `Returns` and
`Calls`. With `reaches = []` these are the premises of `Frame`. `frame ≤ SP ≤ 2^55` is one of them, so a proof also
bounds the frame (`frame_low`). -/
def Calls.Satisfiable (f : Code) (reaches : List Code) (frame : Nat) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State),
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧
    E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧
    ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 frame) frame ∧
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0)

/-- A claim that can be met lends at most 2^55 bytes. -/
theorem Calls.Satisfiable.frame_low {f : Code} {reaches : List Code} {frame : Nat}
    (h : Calls.Satisfiable f reaches frame) : frame ≤ 2^55 :=
  match h with
  | ⟨_, _, _, _, _, _, _, _, _, _, room⟩ => Nat.le_trans room.1 room.2.1

/-- One start state meets every premise of `Scalar` for a function that `reaches` others without a frame (a tail
call): the claim is not empty. Acceptance demands a proof, as for `Calls.Satisfiable`, and builds its TYPE itself. -/
def Scalar.Satisfiable (f : Code) (reaches : List Code) : Prop :=
  ∃ (plan : AccessPlan) (E : Env) (s : State),
    Loaded plan E (f :: reaches) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc f.pc f.text 0) s ∧
    E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret

end CertiFFI.Card.Entry.CallSafety.Claim
end
