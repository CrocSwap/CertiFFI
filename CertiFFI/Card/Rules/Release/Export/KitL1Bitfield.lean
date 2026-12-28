/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Bitfield
public import IsaWitness.Release.Export.KitL1BitfieldDefs
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import IsaWitness.Forms.Export
/-!
# IsaWitness.Release.Export.KitL1Bitfield

Cards 2 gap 4 (Doug D2034): the general bitfield write `Forms.Bitfield.writeResult` (SBFM, BFM,
UBFM and their aliases SBFX, UBFX, BFI, BFXIL, LSL/LSR/ASR (immediate), SXT*/UXT*) for every
`extend`, `inzero`, width and mask pair. `writeResult` is a `writeX64` to `Rd`, so each fact is the
matching `writeX64` lemma:

* `bitfield_hWg`: the GPR file is `Rd` set to `bitfieldG` (a value over the GPR file; BFM reads
  the old `Rd`), as `regForm_gprR`'s `hWg`.
* `bitfield_hW`: PC, `__BranchTaken` and EL are kept.
* `bitfield_kept`: `PSTATE` (so the flags), `SP_EL0`, the vector file, `FPCR`, `FPSR` and TLS are
  kept.
* `bitfield_hWx`: `ExtraKept` (`regForm_extraR`'s `hWx`).
* `bitfield_hWu1`: `UserKeptV1` (`regForm_userV1R`'s `hWu1`); `Rd = 31` writes XZR, so no
  `Rd ≠ 31` side condition.

`ubfm_hW` (SvebCardKit) is `bitfield_hW` at `extend = false`, `inzero = true`.
-/
open IsaWitness.Release.Export.KitL1 (bitfield_hW bitfield_hWg bitfield_hWx bitfield_kept operandG)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

theorem operand_G (n : Nat) (src : BitVec 5) (r : Regs) :
    Forms.LogicalImm.operand n src r = operandG n src r.gpr := rfl

theorem bitfield_hWu1 {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (r : Regs) :
    UserKeptV1 r (Forms.Bitfield.writeResult extend inzero x wmask tmask r) :=
  userKeptV1_writeX64S _ _ _

#print axioms bitfield_hWg
#print axioms bitfield_hW
#print axioms bitfield_kept
#print axioms bitfield_hWx
#print axioms bitfield_hWu1

end CertiFFI.Card.Rules.Release.Export.KitL1
