/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.RetryLookup
import CertiFFI.Card.Entry.CallSafety.JointAligned

/-! Trials for `alignedBoth`: loads and stores for which the listing states 1, each named in the header. Each code is one or two instructions with their real words (`real`, `real_stores`), so a refusal has no other reason than the lists. -/
namespace CertiFFI.Card.Tests.JointClaim.AlignedNames
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Walk
set_option autoImplicit false

/-! ## Loads -/
def one (word : BitVec 32) (op : Listing.Op) (width : Nat) : Code := ⟨0, ⟨0, 1, fun _ => word, fun _ => op, fun i => op.indices i⟩, fun _ => width⟩
def text : CodedArg := ⟨.reg 0, fun xs => xs.head?.map (·.toNat)⟩
def ldrhPost (w : Nat) : Code := one 0x78402401 (.ldrhPost ⟨2, 0, 1⟩) w              -- ldrh w1, [x0], #2
def ldrwPost (w : Nat) : Code := one 0xB8404401 (.ldrPost ⟨0, 4, 0, 1⟩) w            -- ldr w1, [x0], #4
def ldrwU (w : Nat) : Code := one 0xB9400401 (.ldrU ⟨0, 1, 0, 1⟩) w                  -- ldr w1, [x0, #4]
def strPost (w : Nat) : Code := one 0xF8008401 (.strPost ⟨1, 8, 0, 1⟩) w             -- str x1, [x0], #8
def strU (w : Nat) : Code := one 0xF9000401 (.strU ⟨1, 1, 0, 1⟩) w                   -- str x1, [x0, #8]
def ldp (w : Nat) : Code := one 0xA9400801 (.ldp ⟨1, 0, 2, 0, 1⟩) w                  -- ldp x1, x2, [x0]
def ldrb : Code := one 0x39400401 (.ldrbU ⟨1, 0, 1⟩) 1                               -- ldrb w1, [x0, #1]
/-- `ldrh w1, [x0], #2` and then `ldr w1, [x0], #4`. -/
def two (w v : Nat) : Code := ⟨0, ⟨0, 2, fun i => if i = 0 then 0x78402401 else 0xB8404401, fun i => if i = 0 then .ldrhPost ⟨2, 0, 1⟩ else .ldrPost ⟨0, 4, 0, 1⟩, fun i => (if i = 0 then Listing.Op.ldrhPost ⟨2, 0, 1⟩ else .ldrPost ⟨0, 4, 0, 1⟩).indices i⟩, fun i => if i = 0 then w else v⟩
theorem real : [ldrhPost 1, ldrwPost 1, ldrwU 1, strPost 1, strU 1, ldp 1, ldrb, two 1 1].all (fun f => f.text.check 0) = true := by decide +kernel

theorem right : (alignedBoth [(0, 0)] [] [] [] (ldrhPost 1) [] && alignedBoth [(0, 0)] [] [] [] (ldrwPost 1) [] && alignedBoth [(0, 0)] [] [] [] (ldrwU 1) [] && alignedBoth [(0, 0), (0, 1)] [] [] [] (two 1 1) []) = true := by decide +kernel
theorem right_called : alignedBoth [(1, 0)] [] [] [] (strU 8) [ldrhPost 1] = true := by decide +kernel
/-- 1. States 1 and stands not in the list: with no list, with a list that names another one, and in a called function. -/
theorem refused_unnamed : (alignedBoth [] [] [] [] (ldrhPost 1) [] || alignedBoth [(0, 0)] [] [] [] (two 1 1) [] || alignedBoth [(0, 1)] [] [] [] (two 1 1) [] || alignedBoth [(0, 0)] [] [] [] (ldrhPost 1) [ldrwPost 1]) = false := by decide +kernel
/-- 2. An entry that is no load of this kind: a store, a pair, a load of one byte. -/
theorem refused_others : [strPost 1, strU 1, ldp 1, ldrb].any (fun f => alignedBoth [(0, 0)] [] [] [] f []) = false := by decide +kernel
/-- 3. The same stores and the pair, stating 1, beside a right entry. -/
theorem refused_beside : [strPost 1, strU 1, ldp 1].any (fun f => alignedBoth [(0, 0)] [] [] [] (ldrhPost 1) [f] || alignedBoth [(0, 0), (1, 0)] [] [] [] (ldrhPost 1) [f]) = false := by decide +kernel
/-- and with their full alignment the same ones are accepted there. -/
theorem others_full : [strPost 8, strU 8, ldp 8, ldrb].all (fun f => alignedBoth [(0, 0)] [] [] [] (ldrhPost 1) [f]) = true := by decide +kernel
/-- 4. States 2 where 4 is full, named or not. -/
theorem refused_between : (alignedBoth [(0, 0)] [] [] [] (ldrwPost 2) [] || alignedBoth [(0, 0)] [] [] [] (two 1 2) [] || alignedBoth [(0, 0), (0, 1)] [] [] [] (two 1 2) []) = false := by decide +kernel
/-- 5. An entry in no known code: behind the end, and in a function that is not there. -/
theorem refused_nowhere : (alignedBoth [(0, 0), (0, 1)] [] [] [] (ldrhPost 1) [] || alignedBoth [(0, 0), (1, 0)] [] [] [] (ldrhPost 1) []) = false := by decide +kernel
/-- 6. An entry whose listing states the full size. -/
theorem refused_full : (alignedBoth [(0, 0)] [] [] [] (ldrhPost 2) [] || alignedBoth [(0, 0), (0, 1)] [] [] [] (two 1 4) []) = false := by decide +kernel
/-- 7. Twice, or in the wrong order. -/
theorem refused_twice : (alignedBoth [(0, 0), (0, 0)] [] [] [] (ldrhPost 1) [] || alignedBoth [(0, 1), (0, 0)] [] [] [] (two 1 1) []) = false := by decide +kernel
/-- 8. Beside an array at any address. -/
theorem refused_any : alignedBoth [(0, 0)] [] [] [⟨1, .reg 1, .anywhere 8, .read⟩] (ldrhPost 1) [] = false := by decide +kernel
/-- 9. Beside `coded` a list that is not empty must name ALL of them; the empty list leaves everything as it is. -/
theorem coded_list : (alignedBoth [(0, 0)] [] [text] [] (ldrhPost 1) [ldrwU 1] = false) ∧ alignedBoth [(0, 0), (1, 0)] [] [text] [] (ldrhPost 1) [ldrwU 1] = true ∧ alignedBoth [] [] [text] [] (ldrwU 1) [] = true ∧ alignedBoth [] [] [text] [] (ldrhPost 1) [] = false := by decide +kernel

/-! ## The form of the entries: does the finished line `fun _ _ _ => by rfl` still prove the field for EVERY load address? -/
def at_ (f : Code) (base : BitVec 64) : Code := { f with pc := base + 0x1234#64 }
theorem pairs_by_rfl : Load.All .anywhere fun base => alignedBoth [(0, 0), (1, 0)] [] [] [] (at_ (ldrhPost 1) base) [at_ (ldrwPost 1) base] = true := fun _ _ _ => by rfl

/-! ## Stores -/
def stur12 (w : Nat) : Code := one 0xF804C27F (.stur ⟨1, 76, 19, 31⟩) w              -- stur xzr, [x19, #76]
def strh (w : Nat) : Code := one 0x79000401 (.strhU ⟨1, 0, 1⟩) w                     -- strh w1, [x0, #2]
def sturh (w : Nat) : Code := one 0x78001001 (.sturh ⟨1, 0, 1⟩) w                    -- sturh w1, [x0, #1]
def strhReg (w : Nat) : Code := one 0x78226801 (.strhReg ⟨2, 3, 0, 0, 1⟩) w           -- strh w1, [x0, x2]
def stp (w : Nat) : Code := one 0xA9000801 (.stp ⟨1, 0, 2, 0, 1⟩) w                  -- stp x1, x2, [x0]
def strPre (w : Nat) : Code := one 0xF8008C01 (.strPre ⟨1, 8, 0, 1⟩) w               -- str x1, [x0, #8]!
def strb : Code := one 0x39000401 (.strbU ⟨1, 0, 1⟩) 1                               -- strb w1, [x0, #1]
theorem real_stores : [stur12 1, strh 1, sturh 1, strhReg 1, stp 1, strPre 1, strb, strU 1, strPost 1].all (fun f => f.text.check 0) = true := by decide +kernel
theorem right_stores : [stur12 1, strU 1, strh 1, sturh 1].all (fun f => alignedBoth [] [(0, 0)] [] [] f [] && alignedBoth [] [(1, 0)] [] [] (ldrwU 4) [f]) = true := by decide +kernel
theorem right_both : (alignedBoth [(0, 0)] [(1, 0)] [] [] (ldrhPost 1) [stur12 1] && alignedBoth [(0, 0)] [] [] [] (ldrhPost 1) [stur12 8]) = true := by decide +kernel
theorem refused_kind : (alignedBoth [(0, 0)] [] [] [] (stur12 1) [] || alignedBoth [] [(0, 0)] [] [] (ldrwU 1) [] || alignedBoth [(1, 0)] [(0, 0)] [] [] (ldrwU 1) [stur12 1]) = false := by decide +kernel
/-- The test is symmetric: a list of one kind does not free the other kind, also beside `coded`. -/
theorem refused_silent : (alignedBoth [] [(1, 0)] [] [] (ldrwU 1) [stur12 1] || alignedBoth [(0, 0)] [] [] [] (ldrwU 1) [stur12 1] || alignedBoth [] [(1, 0)] [text] [] (ldrwU 1) [stur12 1] || alignedBoth [] [] [text] [] (stur12 1) []) = false := by decide +kernel
theorem refused_other_stores : [strhReg 1, stp 1, strPre 1, strPost 1, strb].any (fun f => alignedBoth [] [(0, 0)] [] [] f [] || alignedBoth [(0, 0)] [] [] [] f []) = false := by decide +kernel
theorem refused_rest : (alignedBoth [] [(0, 0)] [] [] (stur12 4) [] || alignedBoth [] [(0, 0)] [] [] (stur12 8) [] || alignedBoth [] [(0, 0), (0, 1)] [] [] (stur12 1) [] || alignedBoth [] [(0, 0), (1, 0)] [] [] (stur12 1) [] ||
    alignedBoth [] [(0, 0), (0, 0)] [] [] (stur12 1) [] || alignedBoth [] [(1, 0), (0, 0)] [] [] (stur12 1) [strU 1] || alignedBoth [] [(0, 0)] [] [⟨1, .reg 1, .anywhere 8, .read⟩] (stur12 1) []) = false := by decide +kernel
theorem both_by_rfl : Load.All .anywhere fun base => alignedBoth [(1, 0)] [(0, 0)] [] [] (at_ (stur12 1) base) [at_ (ldrhPost 1) base] = true := fun _ _ _ => by rfl

/-! ## `ldr` with an index register, `strh` and `sturh`: each named, and each forgotten beside another entry that is right. -/
def ldrwReg (w : Nat) : Code := one 0xB8626801 (.ldrReg ⟨0, 2, 3, 0, 0, 1⟩) w         -- ldr w1, [x0, x2]
def ldrxReg (w : Nat) : Code := one 0xF8627801 (.ldrReg ⟨1, 2, 3, 1, 0, 1⟩) w         -- ldr x1, [x0, x2, lsl #3]
def ldrhReg (w : Nat) : Code := one 0x78626801 (.ldrhReg ⟨2, 3, 0, 0, 1⟩) w           -- ldrh w1, [x0, x2]
theorem real_index : [ldrwReg 1, ldrxReg 1, ldrhReg 1].all (fun f => f.text.check 0) = true := by decide +kernel
theorem right_index : [ldrwReg 1, ldrxReg 1].all (fun f => alignedBoth [(0, 0)] [] [] [] f [] && alignedBoth [(1, 0)] [] [] [] (strU 8) [f]) = true := by decide +kernel
theorem refused_index : [ldrwReg 1, ldrxReg 1].any (fun f => alignedBoth [] [] [] [] f [] || alignedBoth [(0, 0)] [] [] [] (ldrwU 1) [f] || alignedBoth [] [(0, 0)] [] [] f [] || alignedBoth [] [(0, 0)] [] [] (stur12 1) [f]) = false := by decide +kernel
theorem refused_index_full : (alignedBoth [(0, 0)] [] [] [] (ldrwReg 4) [] || alignedBoth [(0, 0)] [] [] [] (ldrwReg 2) [] || alignedBoth [(0, 0)] [] [] [] (ldrxReg 4) [] || alignedBoth [(0, 0)] [] [] [] (ldrhReg 1) []) = false := by decide +kernel
theorem refused_half : [strh 1, sturh 1].any (fun f => alignedBoth [] [] [] [] f [] || alignedBoth [] [(0, 0)] [] [] (stur12 1) [f] || alignedBoth [(0, 0)] [] [] [] f [] || alignedBoth [(0, 0)] [] [] [] (ldrwU 1) [f]) = false := by decide +kernel
/-- Beside `coded` with both lists empty nothing is new: `ldr` with an index register and the two stores state their alignment there, as before. -/
theorem coded_as_before : [ldrwReg 1, ldrxReg 1, strh 1, sturh 1].any (fun f => alignedBoth [] [] [text] [] f []) = false := by decide +kernel

/-! ## Interrupted runs: their table asks for more, so a function with such a load of 2 bytes or such a store falls out of those theorems. -/
open CertiFFI.Card.Entry.CallSafety.RetryPlan in
theorem retry_loads : retryOk (.ldrhPost ⟨2, 0, 1⟩) 1 = false ∧ retryOk (.ldrhPost ⟨2, 0, 1⟩) 2 = true ∧ retryOk (.ldrPost ⟨0, 4, 0, 1⟩) 1 = true ∧ retryOk (.ldrhU ⟨1, 0, 1⟩) 1 = false := by decide +kernel
open CertiFFI.Card.Entry.CallSafety.RetryPlan in
theorem retry_index : retryOk (.ldrReg ⟨0, 2, 3, 0, 0, 1⟩) 1 = true ∧ retryOk (.ldrReg ⟨1, 2, 3, 1, 0, 1⟩) 1 = true := by decide +kernel
open CertiFFI.Card.Entry.CallSafety.RetryPlan in
theorem retry_stores : [Listing.Op.stur ⟨1, 76, 19, 31⟩, .strU ⟨1, 1, 0, 1⟩, .strU ⟨0, 1, 0, 1⟩, .strhU ⟨1, 0, 1⟩, .sturh ⟨1, 0, 1⟩].any (fun op => retryOk op 1) = false := by decide +kernel

#print axioms real
#print axioms right
#print axioms right_called
#print axioms refused_unnamed
#print axioms refused_others
#print axioms refused_beside
#print axioms others_full
#print axioms refused_between
#print axioms refused_nowhere
#print axioms refused_full
#print axioms refused_twice
#print axioms refused_any
#print axioms coded_list
#print axioms pairs_by_rfl
#print axioms real_stores
#print axioms right_stores
#print axioms right_both
#print axioms refused_kind
#print axioms refused_silent
#print axioms refused_other_stores
#print axioms refused_rest
#print axioms both_by_rfl
#print axioms retry_loads
#print axioms real_index
#print axioms right_index
#print axioms refused_index
#print axioms refused_index_full
#print axioms refused_half
#print axioms coded_as_before
#print axioms retry_index
#print axioms retry_stores
end CertiFFI.Card.Tests.JointClaim.AlignedNames
