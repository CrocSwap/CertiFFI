/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! A description of `__memcpy_chk`, with the proof that its model is `Fair`. It was read against the machine code of one library: glibc 2.39 of Ubuntu for AArch64.
A theorem that uses it is CONDITIONAL: nothing here says that a real library keeps it. `check` calls it reviewed only with the model of this file. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- `void *__memcpy_chk(void *to, const void *from, size_t n, size_t room)`, to which gcc turns `memcpy(to, from, n)` with `-D_FORTIFY_SOURCE` if it knows the size of the target but not that `n` fits; `room` is that size.
x0 leads to `n` bytes, which are only written, so nothing is asked of what stood there; x1 leads to `n` bytes, which are only read. The two areas share no byte. Both may be local variables of the caller.
THE CALLER OWES `n` ≤ `room`: otherwise the function ends the program and does not come back.
The last part of `allowed`, that both lists are equally long, is true at every call, for both have `n` elements; the model needs it, because it speaks of all pairs of lists.
x0 and x1 are not NULL, also with `n` = 0: glibc's header says so. The library's own memory, `errno` too, may change: the safe side. -/
def memcpyChkSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 2, .fill⟩, ⟨1, .reg 1, .reg 2, .read⟩], inputs := [⟨3, 0, 64, []⟩], answer := .bits 0 0 64,
    allowed := fun c m => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ (c.x 2).toNat ≤ (c.x 3).toNat ∧ m.arrays.1.length = m.arrays.2.1.length }
/-- The `n` bytes at `to` are then those that stand at `from`, and x0 is `to`.
Reviewed only for an assumption with `outside := .quiet` (no system call) and `keeps := []`; `room` of the assumption, the stack, is the author's number. -/
def memcpyChkModel : memcpyChkSays.Model := fun c m out => out.fresh = [] ∧ out.result = c.x 0 ∧ out.left.arrays.1 = m.arrays.2.1

/-- For every allowed call there is an answer, the length stays, and the model looks at nothing that the description does not read. -/
theorem memcpyChk_fair : Says.Fair (.described memcpyChkSays) memcpyChkModel := by
  refine ⟨nofun, fun c m ok => ⟨⟨⟨c.x 0, (), ⟨(), (m.arrays.2.1, (), ()), (), (), (), ()⟩, []⟩, rfl, rfl, rfl⟩, fun out h => ⟨trivial, trivial, ?_, trivial, trivial⟩⟩, ?_⟩
  · have e : out.left.arrays.1 = m.arrays.2.1 := h.2.2
    show List.length (α := BitVec 8) out.left.arrays.1 = _
    rw [e]
    exact ok.2.2.2.symm
  · intro c c' m m' same _ _ sized _ _ _
    have len : m.arrays.1.length = m'.arrays.1.length := sized.1
    have from_ : m.arrays.2.1 = m'.arrays.2.1 := sized.2.1
    have zero : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
    have one : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
    have two : c.x 2 = c'.x 2 := same.2.2.2 2 (by decide)
    have three : (c.x 3).extractLsb' 0 64 = (c'.x 3).extractLsb' 0 64 := same.1 ⟨3, 0, 64, []⟩ (List.mem_singleton.mpr rfl)
    have three : c.x 3 = c'.x 3 := by simpa using three
    constructor
    · funext out
      show (out.fresh = [] ∧ out.result = c.x 0 ∧ out.left.arrays.1 = m.arrays.2.1) = (out.fresh = [] ∧ out.result = c'.x 0 ∧ out.left.arrays.1 = m'.arrays.2.1)
      rw [zero, from_]
    · show (c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ (c.x 2).toNat ≤ (c.x 3).toNat ∧ m.arrays.1.length = m.arrays.2.1.length) = (c'.x 0 ≠ 0#64 ∧ c'.x 1 ≠ 0#64 ∧ (c'.x 2).toNat ≤ (c'.x 3).toNat ∧ m'.arrays.1.length = m'.arrays.2.1.length)
      rw [zero, one, two, three, len, from_]
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
