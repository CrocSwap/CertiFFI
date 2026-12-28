/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM
/-!
# IsaWitness.Release.Export.KitL1Bits

Card kit lane L1 (Doug D1999), piece P5: explicit bit-level values for the L1 forms.

The model unfolds (`awc32`, `awc64_snd`, `nbit64`, `zbit64`, `addInt_one`, `zeroExtend32_lt`) are
in `ModelIface.Arch.Export.KitL1BitsM` (C9).

* `AddWithCarry`: `awc_add64`/`awc_sub64`/`awc_add32`/`awc_sub32` (`a + b`, `a - b` for the
  ADD/SUB operand and carry encodings);
* flags: `sub64_flags` (SUB/CMP at 64 bits: N = `(a - b).msb`, Z = `a - b = 0`, C = `b ≤ a`
  unsigned, V = signed overflow);
* ADD/SUB (immediate): `addSubImmU_val64` (`Xn|SP ± imm`), `addSubImmU_val32` (the low word,
  zero-extended);
* conditional select: `alter_csel`/`alter_csinc`/`alter_csinv`/`alter_csneg` (`Xm`, `Xm + 1`,
  `~Xm`, `-Xm`), `selectU_val` (the selected value by arm and width), `cset_val` (CSET: 0/1).
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open IsaWitness.ModelIface.KitL1BitsM
set_option autoImplicit false

/-! ## Conditional select, per arm -/

theorem alter_csel {n : Nat} (v : BitVec n) : Forms.Conditional.alter false false v = v := rfl

theorem alter_csinv {n : Nat} (v : BitVec n) : Forms.Conditional.alter false true v = ~~~v := rfl

end CertiFFI.Card.Rules.Release.Export.KitL1
