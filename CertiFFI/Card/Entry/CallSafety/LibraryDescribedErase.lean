/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! A description of `__explicit_bzero_chk`, with the proof that its model is `Fair`. It was read against the machine code of one library: glibc 2.39 of Ubuntu for AArch64.
A theorem that uses it is CONDITIONAL: nothing here says that a real library keeps it. `check` calls it reviewed only with the model of this file. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- `void __explicit_bzero_chk(void *to, size_t n, size_t room)`, to which gcc turns `explicit_bzero(to, n)` with `-D_FORTIFY_SOURCE`; `room` is what gcc knows about the size of the target, and 2^64 - 1 if it knows nothing.
x0 leads to `n` bytes, which are only written, so nothing is asked of what stood there. They may be a local variable of the caller. THE CALLER OWES `n` ≤ `room`: otherwise the function ends the program and does not come back.
x0 is not NULL, also with `n` = 0: glibc's header says so. The library's own memory, `errno` too, may change: the safe side. -/
def explicitBzeroChkSays : Described :=
  { library := true, arrays := [⟨1, .reg 0, .reg 1, .fill⟩], inputs := [⟨2, 0, 64, []⟩], answer := .void, allowed := fun c _ => c.x 0 ≠ 0#64 ∧ (c.x 1).toNat ≤ (c.x 2).toNat }
/-- All `n` bytes are 0 afterwards. No result: x0 may hold anything.
NOT SAID: that no copy of the old bytes is left elsewhere, in registers or on the stack. The manual page says the same. Reviewed only for an assumption with `outside := .quiet` (no system call) and `keeps := []`; `room` of the assumption, the stack, is the author's number. -/
def explicitBzeroChkModel : explicitBzeroChkSays.Model := fun _ m out => out.fresh = [] ∧ out.left.arrays.1 = List.replicate m.arrays.1.length 0#8

/-- For every allowed call there is an answer, the length stays, and the model looks at nothing that the description does not read. -/
theorem explicitBzeroChk_fair : Says.Fair (.described explicitBzeroChkSays) explicitBzeroChkModel := by
  refine ⟨nofun, fun _ m _ => ⟨⟨⟨(), (), ⟨(), (List.replicate m.arrays.1.length 0#8, ()), (), (), (), ()⟩, []⟩, rfl, rfl⟩, fun out h => ⟨trivial, trivial, ?_, trivial⟩⟩, ?_⟩
  · have e : out.left.arrays.1 = List.replicate m.arrays.1.length 0#8 := h.2
    show List.length (α := BitVec 8) out.left.arrays.1 = _
    rw [e, List.length_replicate]
  · intro c c' m m' same _ _ sized _ _ _
    have len : m.arrays.1.length = m'.arrays.1.length := sized.1
    have zero : c.x 0 = c'.x 0 := same.2.2.2 0 (by decide)
    have one : c.x 1 = c'.x 1 := same.2.2.2 1 (by decide)
    have two : (c.x 2).extractLsb' 0 64 = (c'.x 2).extractLsb' 0 64 := same.1 ⟨2, 0, 64, []⟩ (List.mem_singleton.mpr rfl)
    have two : c.x 2 = c'.x 2 := by simpa using two
    constructor
    · funext out
      show (out.fresh = [] ∧ out.left.arrays.1 = List.replicate m.arrays.1.length 0#8) = (out.fresh = [] ∧ out.left.arrays.1 = List.replicate m'.arrays.1.length 0#8)
      rw [len]
    · show (c.x 0 ≠ 0#64 ∧ (c.x 1).toNat ≤ (c.x 2).toNat) = (c'.x 0 ≠ 0#64 ∧ (c'.x 1).toNat ≤ (c'.x 2).toNat)
      rw [zero, one, two]
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
