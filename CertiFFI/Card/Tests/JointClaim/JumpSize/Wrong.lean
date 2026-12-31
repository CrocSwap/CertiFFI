/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.JumpSize.Example
/-! WRONG CASES for a jump through a register that lands in our own code. Each is refused for the reason that its name says.
1. `far_size` in jump_size.c is the same function, but its jump lands 4 bytes further, behind the instruction that saves x30. With the header of `jump_size`, moved to it, its jump is no step of the claim.
2. Headers that the check refuses: a place outside the code, a place inside an instruction, a number of steps. A called function that makes system calls is accepted: of it the claim assumes `PagesStay`.
A page that IS guarded: `not_landed_br` and `not_landed_blr` in JointClaimLand.lean. -/
noncomputable section
namespace CertiFFI.Card.Tests.JumpSize.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000

/-- `far_size` stands at 0x1000081c: cbz x0; adr x16, instruction 6 (not 5); br x16. This is what its `adr` writes. -/
def farTarget : BitVec 64 := 0x10000820#64 + AddressRelative.displacement false (AddressRelative.Adr.operands ⟨0, 5, 16⟩)
/-- These operands are the word that stands in the program file: objdump shows 100000b0 at 0x10000820. -/
theorem far_word : AddressRelative.Adr.encode ⟨0, 5, 16⟩ = 0x100000b0#32 := by decide +kernel
/-- The place that its claim would name: instruction 5, the same as in `jump_size`. -/
def named : List (BitVec 64) := [0x1000081c#64 + 4#64 * 5#64]
theorem four_bytes_further : farTarget = 0x1000081c#64 + 4#64 * 5#64 + 4#64 := by decide +kernel
theorem jump_too_far {plan : AccessPlan} {E : Env} {u v : IsaWitness.Std.State} (here : v.regs._PC = farTarget) : ¬ Landing plan E named u v :=
  not_named (by rw [here]; decide +kernel)

/-- The certificate's header is accepted … -/
theorem right : header.sound 528 = true := (result).sound
/-- … a place behind the last instruction is not, … -/
theorem outside_the_code : { header with lands := [0x1000081c] }.landsSound = false := by decide +kernel
/-- … nor one inside an instruction, … -/
theorem inside_an_instruction : { header with lands := [0x10000806] }.landsSound = false := by decide +kernel
/-- … A called function that may make system calls is accepted, for the claim assumes of it that it leaves these pages as they were (`PagesStay`), … -/
theorem system_calls : { header with assumed := [{ strlen with outside := .system .none }] }.landsSound = true := by decide +kernel
/-- … so an allocator, too. … -/
theorem allocator : { header with assumed := [{ strlen with says := .library .malloc, outside := .system (.gives (.reg 0)) }] }.landsSound = true := by decide +kernel
theorem gives_back : { header with assumed := [{ strlen with says := .library .free, outside := .system (.takes 0) }] }.landsSound = true := by decide +kernel
/-- … But nobody can name a number of steps. -/
theorem counted (n : header.Seen → header.Held → Nat) : (header.lands.isEmpty || (some n).isNone) = false := rfl
end CertiFFI.Card.Tests.JumpSize.Wrong
end
