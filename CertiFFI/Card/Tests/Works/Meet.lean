/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksMeet

/-! Headers with the expected answers of `easy` and `doubtful` (WorksMeet.lean).
If one fails, that is a finding: do not turn the example round. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.MeetTests

/-- 8 or 16 bytes with free fields. -/
abbrev one (p : Place) (u : Use) : Block := ⟨p, 8, 8, [⟨0, 8, 1, []⟩], u, false, false⟩
abbrev two (p : Place) (u : Use) : Block := ⟨p, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], u, false, false⟩
/-- 8 bytes that hold the number `n`. -/
abbrev tag (r n : Nat) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, [(n, n)]⟩], .read, false, false⟩
abbrev text (p : Place) (n : Nat) (u : Use) : ArrayArg := ⟨1, p, .fixed n, u⟩
/-- What the pointer in the first field of the struct at x`r` points to. -/
abbrev behind (r : Nat) : Place := .stored (.reg r) 0

/-- The header check, `easy`, `doubtful`. -/
abbrev ask (blocks : List Block) (arrays : List ArrayArg := []) (meet : List (Nat × Nat × Meet) := []) (maxStack : Nat := 0) : Bool × Bool × List (Nat × Nat) :=
  (Works.headerSound blocks arrays [] meet 18 .void [] maxStack, easy blocks arrays meet maxStack, doubtful blocks arrays meet maxStack)

/-! ## Accepted -/
/-- A1. `move(d, s)`, where d = s is permitted. -/
example : ask [two (.reg 0) .fill, two (.reg 1) .read] [] [(1, 2, .same)] = (true, true, []) := by decide +kernel
/-- A2. The same without the entry: only for d apart from s. -/
example : ask [two (.reg 0) .fill, two (.reg 1) .read] = (true, true, []) := by decide +kernel
/-- A3. `t->v = c->ptr->v; t->n = c->n`. -/
example : ask [two (.reg 0) .read, one (behind 0) .read, two (.reg 1) .fill] = (true, true, []) := by decide +kernel
/-- A4, A5. `swap(a, b)`, both written, without and with a stack frame. The call with a = b is not covered. -/
example : ask [two (.reg 0) .update, two (.reg 1) .update] = (true, true, []) := by decide +kernel
example : ask [two (.reg 0) .update, two (.reg 1) .update] [] [] 16 = (true, true, []) := by decide +kernel
/-- A6. Nothing is written. -/
example : ask [two (.reg 0) .read, two (.reg 1) .read] = (true, true, []) := by decide +kernel
/-- A7. One struct. -/
example : ask [two (.reg 0) .update] [] [] 16 = (true, true, []) := by decide +kernel
/-- A8. tag = 1 and tag = 2: never one struct, and the message must say it. -/
example : ask [tag 0 1, tag 1 2, one (.reg 2) .fill] = (true, true, [(1, 2)]) := by decide +kernel
/-- A9. A large result through x8. -/
example : ask [two (.reg 0) .read, two (.reg 1) .read, two (.reg 8) .fill] = (true, true, []) := by decide +kernel
/-- N1. Arrays only, as before: x0 = x1 puts the third array on the second one. Only the message line of this pair names it. -/
example : ask [] [text (.reg 0) 16 .read, text (.after (.reg 0) 16) 16 .fill, text (.reg 1) 32 .read] = (true, true, []) := by decide +kernel
/-- N2. As N1: a = b and b = c, then the two written arrays are one. -/
example : ask [] [text (.reg 0) 16 .fill, text (.reg 1) 16 .read, text (.reg 2) 16 .fill] [(1, 2, .same), (2, 3, .same)] = (true, true, []) := by decide +kernel
/-- N3. A struct in the stack arguments, and no frame. -/
example : ask [one (.belowSP 0) .read, one (.reg 1) .fill] = (true, true, []) := by decide +kernel
/-- N5. As one piece of memory, bytes 0 to 7 would be a pointer and elements of an array. -/
example : ask [one (.reg 0) .read, one (behind 0) .read, one (.reg 2) .fill] [text (.reg 1) 8 .read] = (true, true, [(1, 4)]) := by decide +kernel
/-- N6. Two fields with ranges against one: also a call with x1 = x0 + 8 is not covered. -/
example : ask [⟨.reg 0, 16, 8, [⟨0, 8, 1, [(1, 1)]⟩, ⟨8, 8, 1, [(5, 5)]⟩], .read, false, false⟩,
    ⟨.reg 1, 16, 8, [⟨0, 8, 1, [(2, 2)]⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, one (.reg 2) .fill] = (true, true, [(1, 2)]) := by decide +kernel

/-! Each of these catches one mistake in `doubtful` that no test above catches. -/
/-- D1. A pair with `.any` is asked, though one of the two is written. -/
example : ask [tag 0 1] [text (.reg 1) 8 .update] [(1, 2, .any)] = (true, true, [(1, 2)]) := by decide +kernel
/-- D2. Only the alignments disagree (`oneRest`): x1 leaves the remainder 4 when divided by 8, x0 leaves 0. -/
example : ask [one (.reg 0) .read, ⟨.reg 1, 4, 4, [], .read, false, false⟩, one (.before (.reg 1) 12) .read, one (.reg 2) .fill] =
    (true, true, [(1, 2)]) := by decide +kernel
/-- D3. The offset moves together with the pointer: as one struct, x1 + 8 is x0. -/
example : ask [tag 0 1, ⟨.after (.reg 1) 8, 8, 8, [⟨0, 8, 1, [(2, 2)]⟩], .read, false, false⟩, one (.reg 2) .fill] = (true, true, [(1, 2)]) := by decide +kernel
/-- D4. A written pair that is not in `meet` is not asked: it has its own line in the message. -/
example : ask [tag 0 1, ⟨.reg 1, 8, 8, [⟨0, 8, 1, [(2, 2)]⟩], .update, false, false⟩] = (true, true, []) := by decide +kernel
/-- D5. The order of the list: by the larger position first. The tool must use the same order. -/
example : ask [tag 0 1, tag 1 1, tag 2 2, tag 3 2, one (.reg 4) .fill] = (true, true, [(1, 3), (2, 3), (1, 4), (2, 4)]) := by decide +kernel

/-! ## Refused by `easy`. The header check lets all of them pass. -/
/-- R1. c = d makes `*c->p` and `*d->p` one struct. -/
example : (ask [one (.reg 0) .read, one (.reg 1) .read, one (behind 0) .update, one (behind 1) .read]).2.1 = false := by decide +kernel
/-- R2. Two pointer fields of one struct. -/
example : (ask [two (.reg 0) .read, one (behind 0) .update, one (.stored (.reg 0) 8) .read]).2.1 = false := by decide +kernel
/-- R3. d = s and s = q give d = q. -/
example : (ask [two (.reg 0) .fill, two (.reg 1) .read, two (.reg 2) .read] [] [(1, 2, .same)]).2.1 = false := by decide +kernel
/-- R4. Two entries. -/
example : (ask [two (.reg 0) .fill, two (.reg 1) .read, two (.reg 2) .read] [] [(1, 2, .same), (1, 3, .same)]).2.1 = false := by decide +kernel
/-- R5. `.any`. -/
example : (ask [two (.reg 0) .fill, two (.reg 1) .read] [] [(1, 2, .any)]).2.1 = false := by decide +kernel
/-- R6. `move` with a frame. Stricter than needed. -/
example : (ask [two (.reg 0) .fill, two (.reg 1) .read] [] [(1, 2, .same)] 16).2.1 = false := by decide +kernel
/-- R7. x1 = SP puts the third struct into the lent stack. -/
example : (ask [one (.belowSP 0) .read, one (.reg 1) .read, one (.before (.reg 1) 16) .read] [] [] 16).2.1 = false := by decide +kernel
/-- R8. Two structs at one pointer, one written. Stricter than needed. -/
example : (ask [one (.reg 0) .update, one (.after (.reg 0) 8) .read, one (.reg 1) .read]).2.1 = false := by decide +kernel
/-- R9. A list: `c->next` is written, and c->next = c is possible. -/
example : (ask [two (.reg 0) .read, two (.stored (.reg 0) 8) .update]).2.1 = false := by decide +kernel
/-- N4. A written struct in the stack arguments. -/
example : (ask [one (.belowSP 0) .fill, one (.reg 1) .read]).2.1 = false := by decide +kernel
/-- E1. `move` with an array q: d = s and s = q give d = q. -/
example : (ask [two (.reg 0) .fill, two (.reg 1) .read] [text (.reg 2) 16 .read] [(1, 2, .same)]).2.1 = false := by decide +kernel
/-- E2. An array counted from the register of a written struct. -/
example : (ask [one (.reg 0) .fill, one (.reg 1) .read] [text (.after (.reg 0) 8) 8 .read]).2.1 = false := by decide +kernel
/-- The header check passes R1 to R9, N4, E1 and E2, so only `easy` stops them. -/
example : [ask [one (.reg 0) .read, one (.reg 1) .read, one (behind 0) .update, one (behind 1) .read],
    ask [two (.reg 0) .read, one (behind 0) .update, one (.stored (.reg 0) 8) .read],
    ask [two (.reg 0) .fill, two (.reg 1) .read, two (.reg 2) .read] [] [(1, 2, .same)],
    ask [two (.reg 0) .fill, two (.reg 1) .read, two (.reg 2) .read] [] [(1, 2, .same), (1, 3, .same)],
    ask [two (.reg 0) .fill, two (.reg 1) .read] [] [(1, 2, .any)],
    ask [two (.reg 0) .fill, two (.reg 1) .read] [] [(1, 2, .same)] 16,
    ask [one (.belowSP 0) .read, one (.reg 1) .read, one (.before (.reg 1) 16) .read] [] [] 16,
    ask [one (.reg 0) .update, one (.after (.reg 0) 8) .read, one (.reg 1) .read],
    ask [two (.reg 0) .read, two (.stored (.reg 0) 8) .update],
    ask [one (.belowSP 0) .fill, one (.reg 1) .read],
    ask [two (.reg 0) .fill, two (.reg 1) .read] [text (.reg 2) 16 .read] [(1, 2, .same)],
    ask [one (.reg 0) .fill, one (.reg 1) .read] [text (.after (.reg 0) 8) 8 .read]].all (·.1) = true := by decide +kernel

/-! ## Refused elsewhere -/
/-- R10. A8 with an empty list: acceptance compares, and the lists differ. -/
example : (doubtful [tag 0 1, tag 1 2, one (.reg 2) .fill] [] [] 0 == []) = false := by decide +kernel
/-- T1. `swap` with `.same`: both are written, the header check refuses it. -/
example : (ask [two (.reg 0) .update, two (.reg 1) .update] [] [(1, 2, .same)]).1 = false := by decide +kernel

end CertiFFI.Card.Entry.CallSafety.Claim.Memory.MeetTests
end
