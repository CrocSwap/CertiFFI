/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Programs.Signer.Function.Card.InstructionKinds

/-! `InstructionKinds.clean` can fail: one planted instruction of a refused kind, at any place in any code, makes it false.
The list has one or more real instructions of each kind. The second list shows that ordinary instructions pass. -/

namespace PlantedInstructions
open CertiFFI.Programs.Signer.Function.Card.InstructionKinds

/-- `words` with the instruction at place `k` replaced by `w`. -/
def plant (words : Nat → BitVec 32) (k : Nat) (w : BitVec 32) (i : Nat) : BitVec 32 := if i = k then w else words i

theorem planted_is_found {n k : Nat} (words : Nat → BitVec 32) {w : BitVec 32} (hk : k < n) (h : refused w = true) :
    clean n (plant words k w) = false := by
  rw [← Bool.not_eq_true, clean_iff]
  intro all
  have := all k hk
  simp [plant, h] at this

def refusedKinds : List (String × BitVec 32) := [
  ("ic ivau, x0", 0xd50b7520#32), ("ic iallu", 0xd508751f#32), ("dc cvau, x0", 0xd50b7b20#32),
  ("dc civac, x0", 0xd50b7e20#32), ("dc zva, x0", 0xd50b7420#32), ("mrs x0, fpcr", 0xd53b4400#32),
  ("msr fpcr, x0", 0xd51b4400#32), ("mrs x0, fpsr", 0xd53b4420#32), ("msr fpsr, x0", 0xd51b4420#32),
  ("mrs x0, fpexc32_el2", 0xd53c5300#32), ("mrs x0, nzcv", 0xd53b4200#32), ("smstart", 0xd503477f#32),
  ("smstop za", 0xd503447f#32), ("nop", 0xd503201f#32), ("dsb sy", 0xd5033f9f#32),
  ("fadd d0, d1, d2", 0x1e622820#32), ("fmov d0, x0", 0x9e670000#32), ("fcvtzs x0, d0", 0x9e780000#32),
  ("fmla v0.2d, v1.2d, v2.2d", 0x4e62cc20#32), ("ldr q0, [x0]", 0x3dc00000#32), ("str d0, [x0]", 0xfd000000#32),
  ("ldp q0, q1, [x0]", 0xad400400#32), ("fadd z0.d, z1.d, z2.d", 0x65c20020#32), ("udf #0", 0x00000000#32)]

theorem all_refused : refusedKinds.all (fun p => refused p.2) = true := by decide +kernel

def ordinary : List (String × BitVec 32) := [
  ("ldr x0, [x1]", 0xf9400020#32), ("stp x29, x30, [sp, #-16]!", 0xa9bf7bfd#32), ("add x0, x1, x2", 0x8b020020#32),
  ("umulh x0, x1, x2", 0x9bc27c20#32), ("b.eq", 0x54000040#32), ("ret", 0xd65f03c0#32), ("mrs x16, dit", 0xd53b42b0#32),
  ("msr dit, x16", 0xd51b42b0#32), ("msr dit, #1", 0xd503415f#32), ("msr ssbs, #0", 0xd503403f#32), ("sb", 0xd50330ff#32)]

theorem none_refused : ordinary.all (fun p => !refused p.2) = true := by decide +kernel

end PlantedInstructions
