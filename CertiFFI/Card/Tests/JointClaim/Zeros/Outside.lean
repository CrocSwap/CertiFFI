/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Zeros.Example
/-! Which bytes the claim of zeros.c lets the function read in the call of Example.lean: NOT the byte at 2^61, to which the piece of kind 1 points, and NOT the one at 2^60, to which a buffer of 0 bytes points.
Two wrong programs read them: one that loads data[0] before it looks at `kind`, and one with `j <= len`. Each step of a proof must show `SpanAt P` for the byte that it reads, with this `P`; here it can't. -/
noncomputable section
namespace CertiFFI.Card.Tests.Zeros.Outside
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Interrupt (SpanAt)
open Example
set_option autoImplicit false
/-- As in `works`. -/
abbrev P : BitVec 64 → Prop := InAreas (header.allAreas 0 s0 () 0 held ++ header.errnoArea own)
theorem no_byte (q : BitVec 64) (h : 0x100000058 ≤ q.toNat) : ¬ P q := by
  rintro ⟨a, mem, j, lt, eq⟩
  have mem : a ∈ [(⟨true, 0x2000#64, 0⟩ : Area), ⟨false, 0x100000000#64, 80⟩, ⟨false, 0x100000000#64, 0⟩, ⟨false, 0x100000050#64, 4⟩, ⟨false, 0x100000050#64, 3⟩] := by
    rw [areas_] at mem; simpa [Header.errnoArea] using mem
  have e := congrArg BitVec.toNat eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e lt <;> omega
/-- `data[0]` before `kind`. -/
theorem early : ¬ SpanAt P 0x2000000000000000#64 1 1 := fun h => no_byte _ (by decide) (h.3 0 (by decide))
/-- `j <= len` with `len` = 0. -/
theorem far : ¬ SpanAt P 0x1000000000000000#64 1 1 := fun h => no_byte _ (by decide) (h.3 0 (by decide))
#print axioms early
#print axioms far
end CertiFFI.Card.Tests.Zeros.Outside
end
