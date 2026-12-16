/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# The ABI view (PHASE-C-ARCH §4, lane 3). Definitions only.

The ABI vocabulary reads a state only through this record: the user registers a function card
talks about, and the EL0 byte view with read and execute permission. It names no Sail or OSWitness
constant, so the vocabulary stays program- and model-agnostic (C-generic). A card instantiates it
from the state it reasons on (OSWitness `userSide`: `regs` for the register fields (`fpcr` is `fpControl`), `mem` for
`mem`, `map`'s `perms.read`/`perms.exec` for `readable`/`exec`).
-/
@[expose] public section
namespace CertiFFI.Generic.Abi
set_option autoImplicit false

abbrev VA := BitVec 64

/-- What the ABI vocabulary reads of a state. -/
structure View where
  pc : BitVec 64
  /-- SP_EL0. -/
  sp : BitVec 64
  /-- X0..X30. -/
  gpr : Fin 31 → BitVec 64
  /-- The low 128 bits of V0..V31. -/
  vlow : Fin 32 → BitVec 128
  /-- FPCR. -/
  fpcr : BitVec 64
  /-- PSTATE.DIT. -/
  dit : BitVec 1
  /-- PSTATE.SSBS. -/
  ssbs : BitVec 1
  /-- The byte an EL0 data read of `va` returns (none: the read faults). -/
  mem : VA → Option (BitVec 8)
  /-- `va`'s page maps with EL0 read permission. -/
  readable : VA → Bool
  /-- `va`'s page maps with EL0 execute permission. -/
  exec : VA → Bool

/-- X`i`, for `i < 31`. -/
def View.x (v : View) (i : Nat) (h : i < 31 := by decide) : BitVec 64 := v.gpr ⟨i, h⟩

/-- D`i`: the low 64 bits of V`i`. -/
def View.d (v : View) (i : Nat) (h : i < 32 := by decide) : BitVec 64 :=
  (v.vlow ⟨i, h⟩).extractLsb' 0 64

end CertiFFI.Generic.Abi
end
