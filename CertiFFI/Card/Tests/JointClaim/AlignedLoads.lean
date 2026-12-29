/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim

/-! Trials for the field `aligned` of the joint claim: which accesses may state alignment 1. Each code here is one instruction with its real word
(`real`), so a refusal has no other reason than the alignment. Exclusive loads and stores have no name in `Listing.Op`, so no listing can hold one. -/
namespace CertiFFI.Card.Tests.JointClaim.AlignedLoads
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Walk
set_option autoImplicit false

def one (word : BitVec 32) (op : Listing.Op) (width : Nat) : Code := ⟨0, ⟨0, 1, fun _ => word, fun _ => op, fun i => op.indices i⟩, fun _ => width⟩
/-- An argument whose first byte tells its length. -/
def text : CodedArg := ⟨.reg 0, fun xs => xs.head?.map (·.toNat)⟩

/-- `ldr x1, [x0, #8]`, `ldrh w1, [x0, #2]`, `ldrsh x1, [x0, #2]`, `ldrsw x1, [x0, #4]`, then `ldur x1, [x0, #1]`, `ldurh`, `ldursh x1`, `ldursw` at the same place. -/
def plain (width : Nat) : List Code :=
  [one 0xF9400401 (.ldrU ⟨1, 1, 0, 1⟩) width, one 0x79400401 (.ldrhU ⟨1, 0, 1⟩) width, one 0x79800401 (.ldrshU ⟨0, 1, 0, 1⟩) width, one 0xB9800401 (.ldrswU ⟨1, 0, 1⟩) width,
   one 0xF8401001 (.ldur ⟨1, 1, 0, 1⟩) width, one 0x78401001 (.ldurh ⟨1, 0, 1⟩) width, one 0x78801001 (.ldursh ⟨0, 1, 0, 1⟩) width, one 0xB8801001 (.ldursw ⟨1, 0, 1⟩) width]
def str (width : Nat) : Code := one 0xF9000401 (.strU ⟨1, 1, 0, 1⟩) width            -- str x1, [x0, #8]
def stur (width : Nat) : Code := one 0xF8001001 (.stur ⟨1, 1, 0, 1⟩) width           -- stur x1, [x0, #1]
def ldp (width : Nat) : Code := one 0xA9400801 (.ldp ⟨1, 0, 2, 0, 1⟩) width          -- ldp x1, x2, [x0]
def stp (width : Nat) : Code := one 0xA9000801 (.stp ⟨1, 0, 2, 0, 1⟩) width          -- stp x1, x2, [x0]
def post (width : Nat) : Code := one 0xF8408401 (.ldrPost ⟨1, 8, 0, 1⟩) width        -- ldr x1, [x0], #8

theorem real : (plain 1 ++ [str 1, stur 1, ldp 1, stp 1, post 1]).all (fun f => f.text.check 0) = true := by decide +kernel

/-- With an argument in `coded`, each of the eight plain loads may state 1, in the function itself and in one that it calls. -/
theorem allowed : (plain 1).all (fun f => alignedIn [text] [] f [] && alignedIn [text] [] (str 8) [f]) = true := by decide +kernel
/-- Without one, none may: neither in the function nor in one that it calls. -/
theorem refused_without : (plain 1).any (fun f => alignedIn [] [] f [] || alignedIn [] [] (str 8) [f]) = false := by decide +kernel
/-- Stores, pairs, and loads that move the register may not state 1, also with such an argument. -/
theorem refused_others : [str 1, stur 1, ldp 1, stp 1, post 1].any (fun f => alignedIn [text] [] f [] || alignedIn [text] [] (str 8) [f]) = false := by decide +kernel
/-- With their full alignment the same ones are accepted, so the refusal above is one of the alignment. -/
theorem others_full : [str 8, stur 8, ldp 8, stp 8, post 8].all (fun f => alignedIn [text] [] f [] && alignedIn [] [] f []) = true := by decide +kernel
/-- 1 or the full alignment, nothing between: `ldr x1, [x0, #8]` that states 2 or 4. -/
theorem refused_between : [2, 4].any (fun w => alignedIn [text] [] (one 0xF9400401 (.ldrU ⟨1, 1, 0, 1⟩) w) []) = false := by decide +kernel

/-- Without an argument in `coded` the field is the one of version 7, letter by letter. -/
theorem as_before (arrays : List ArrayArg) (f : Code) (reaches : List Code) :
    alignedIn [] arrays f reaches = (alignedFor arrays f && reaches.all Code.aligned) := rfl
/-- With one, a listing that states every alignment is still accepted. -/
theorem full_is_enough (coded : List CodedArg) (f : Code) (reaches : List Code) (full : (f :: reaches).all Code.aligned = true) : alignedIn coded [] f reaches = true := by
  match coded with
  | [] => simpa [alignedIn, alignedFor] using full
  | _ :: _ =>
    refine List.all_eq_true.mpr fun c hc => List.all_eq_true.mpr fun i hi => ?_
    have h := List.all_eq_true.mp (List.all_eq_true.mp full c hc) i hi
    simp only [h, Bool.true_or]

#print axioms real
#print axioms allowed
#print axioms refused_without
#print axioms refused_others
#print axioms others_full
#print axioms refused_between
#print axioms as_before
#print axioms full_is_enough
end CertiFFI.Card.Tests.JointClaim.AlignedLoads
