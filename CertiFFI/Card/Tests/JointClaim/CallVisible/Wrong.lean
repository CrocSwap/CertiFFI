/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.CallVisible.Example
import CertiFFI.Card.Tests.JointClaim.CallVisible.LastExample
/-! WRONG CASES for a call of a function of the same file through the linker's stub (call_visible.c). Each is refused for the reason that its name says. In general: `not_stub_link`, `not_stub_same`, `not_stub_landing` in JointClaimStub.lean. -/
noncomputable section
namespace CertiFFI.Card.Tests.CallVisible.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Entry.CallSafety.Claim.Memory IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The stub of `twice`, as in both proofs. -/
def stub : Stub := ⟨0x510, 0x1ffc0, 0x630, 3, 7, 504⟩
theorem right_stub : stub.check = true := by decide +kernel
/-- The load reads the slot 0x1ffc0. With the slot next to it in the numbers they don't fit. -/
theorem slot_next_to_it : { stub with slot := 0x1ffc8 }.check = false := by decide +kernel
/-- The same four words at another place of the file, on another page, read another slot. -/
theorem stub_on_another_page : { stub with pos := 0x1510 }.check = false := by decide +kernel

/-- ANOTHER FILE HAS TAKEN THE NAME OVER: the loader has written another address than that of our `twice` into the slot. Then the premise `FileData` of both certificates is false, and they say nothing about that process. -/
theorem taken_over {s : IsaWitness.Std.State} {base other : BitVec 64} (bad : other ≠ base + 0x630#64)
    (got : ReadOK s (memory s) (base + 0x1ffc0#64) 8 other) : ¬ FileData s base (More.header.tables base) ∧ ¬ FileData s base (Last.header.tables base) :=
  ⟨not_stub_link (k := stub) (H := More.header) bad got (List.mem_singleton_self _), not_stub_link (k := stub) (H := Last.header) bad got (List.mem_singleton_self _)⟩

/-- The certificate's header is accepted. One that lets the jump land inside an instruction is not, and neither is one that doesn't know the code of `twice`. -/
theorem right : More.header.sound 16 = true := More.result.sound
theorem inside_an_instruction : { More.header with lands := [0x632] }.landsSound = false := by decide +kernel
theorem unknown_function : { More.header with reaches := fun base => [TwiceStub.code base] }.landsSound = false := by decide +kernel
/-- A slot that isn't a whole word of the loader's table is no slot. -/
theorem slot_not_aligned : { More.header with links := [(0x1ffc4, 0x630)] }.sound 16 = false := by decide +kernel
end CertiFFI.Card.Tests.CallVisible.Wrong
end
