/- SPDX-License-Identifier: Apache-2.0 -/
module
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
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- `LogicalImm.operand` from a GPR file: `Xn`/`Wn` (or the zero register) at width `n`, over
`onGpr`, the kit's one GPR-only view. -/
def operandG (n : Nat) (src : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec n :=
  Forms.LogicalImm.operand n src (onGpr g)

theorem operand_G (n : Nat) (src : BitVec 5) (r : Regs) :
    Forms.LogicalImm.operand n src r = operandG n src r.gpr := rfl

/-- The bitfield value from a GPR file (`BFM` reads the old `Rd`). -/
def bitfieldG {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (g : Vector (BitVec 64) 31) : BitVec 64 :=
  BitVec.setWidth 64
    (Forms.Bitfield.result extend inzero (operandG n x.Rd g) (operandG n x.Rn g)
      x.immr.toNat x.imms.toNat wmask tmask)

theorem bitfield_hWg {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (r : Regs) :
    (Forms.Bitfield.writeResult extend inzero x wmask tmask r).gpr =
      r.gpr.setIfInBounds x.Rd.toNat (bitfieldG extend inzero x wmask tmask r.gpr) :=
  writeX64_gprA _ _ _

theorem bitfield_hW {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (r : Regs) :
    (Forms.Bitfield.writeResult extend inzero x wmask tmask r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.Bitfield.writeResult extend inzero x wmask tmask r) =
        Register.__BranchTaken.get r ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r).PSTATE.EL = r.PSTATE.EL :=
  SvebM1b.writeX64_hW _ _ _

theorem bitfield_kept {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (r : Regs) :
    (Forms.Bitfield.writeResult extend inzero x wmask tmask r).PSTATE = r.PSTATE ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r).SP_EL0 = r.SP_EL0 ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r)._Z = r._Z ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r).FPCR = r.FPCR ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r).FPSR = r.FPSR ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r).bank_BitVec_64 .TPIDR_EL0 =
        r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.Bitfield.writeResult extend inzero x wmask tmask r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 :=
  writeX64_kept _ _ _

theorem bitfield_hWx {n : Nat} (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (wmask tmask : BitVec n) (r : Regs) :
    ExtraKept r (Forms.Bitfield.writeResult extend inzero x wmask tmask r) :=
  extraKept_writeX64S _ _ _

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
