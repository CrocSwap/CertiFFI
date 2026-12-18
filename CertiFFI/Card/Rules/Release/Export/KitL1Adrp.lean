/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Val
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
/-!
# IsaWitness.Release.Export.KitL1Adrp

Card kit lane L1 (Doug D1999): the `ADR`/`ADRP` write package for `regForm_nzcv` (boss: C3 needs
`adrp`; l6-contract). The value reads the instruction's own `_PC` through the user view
(`addrRelU`, `addrRel_hWg` in `KitL1Val`), so `Step.nzcvStep`/`Step.regKeep` take it as is.
* `addrRelW`: the write (`X[Rd] := value`, `31` discards);
* `addrRel_hW` (PC, `__BranchTaken`, EL kept), `addrRel_hWf_keep` (flags kept, `G = userNZCV`),
  `addrRel_hK` (`SP_EL0`, vectors, `FPCR`, `FPSR`, TLS kept: no SP target, so no side condition);
  `hprog` is `SvebM1b.btiCases_shape` over `KitL1.addrRel_prog` (sites `[]`), as for the other
  forms;
* `pageOf`, `pageOf_add`: the page of `base + off` for a 4 KiB-aligned `base` is
  `base + pageOf off`; `adrpU_page`: so the `ADRP` value at `pc = base + off` is
  `base + (pageOf off + displacement)`, a value over the load base.
-/
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
set_option autoImplicit false

/-- The ADR/ADRP write: `X[Rd] := value page o` (from `_PC`). -/
def addrRelW (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) : Regs :=
  Forms.AddSubShift.writeX64 o.Rd (Forms.AddressRelative.value page o r) r

theorem addrRel_hW (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) :
    (addrRelW page o r)._PC = r._PC ∧
      Register.__BranchTaken.get (addrRelW page o r) = Register.__BranchTaken.get r ∧
      (addrRelW page o r).PSTATE.EL = r.PSTATE.EL :=
  SvebM1b.writeX64_hW _ _ _

/-- ADR/ADRP keeps the flags (`hWf` with `G = userNZCV`). -/
theorem addrRel_hWf_keep (page : Bool) (o : Forms.AddressRelative.Operands)
    (m : IsaWitness.Std.State) (h : m.regs.PSTATE.EL = 0#2) :
    (addrRelW page o m.regs).PSTATE.N = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 3 3 ∧
      (addrRelW page o m.regs).PSTATE.Z = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 2 2 ∧
      (addrRelW page o m.regs).PSTATE.C = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 1 1 ∧
      (addrRelW page o m.regs).PSTATE.V = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 0 0 :=
  hWf_keep (addrRelW page o) (fun r => (writeX64_kept _ _ r).1) m h

/-- ADR/ADRP keeps `SP_EL0`, the vector file, `FPCR`, `FPSR` and TLS (`Rd = 31` is XZR). -/
theorem addrRel_hK (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) :
    (addrRelW page o r).SP_EL0 = r.SP_EL0 ∧ (addrRelW page o r)._Z = r._Z ∧
      (addrRelW page o r).FPCR = r.FPCR ∧ (addrRelW page o r).FPSR = r.FPSR ∧
      (addrRelW page o r).bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      (addrRelW page o r).bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 :=
  (writeX64_kept _ _ r).2

/-! ## The page value -/

/-- The 4 KiB page of `a`: its low 12 bits cleared. -/
def pageOf (a : BitVec 64) : BitVec 64 := BitVec.updateSubrange a 11 0 0#12

set_option simprocs false in
private theorem pageOf_shift (a : BitVec 64) : pageOf a = (a >>> 12) <<< 12 := by
  ext i hi
  simp only [pageOf, IsaWitness.ModelIface.SailEq.updateSubrange_eq,
    IsaWitness.ModelIface.SailEq.updateSubrange'_eq, BitVec.getElem_or, BitVec.getElem_and,
    BitVec.getElem_not,
    BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  by_cases h : i < 12
  · simp [h]
  · have e : 12 + (i - 12) = i := by omega
    simp [h, e, hi]

theorem pageOf_toNat (a : BitVec 64) : (pageOf a).toNat = a.toNat / 4096 * 4096 := by
  rw [pageOf_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := a.isLt
  apply Nat.mod_eq_of_lt
  omega

/-- For a 4 KiB-aligned `base`, the page of `base + off` is `base + pageOf off`. -/
theorem pageOf_add (base off : BitVec 64) (h : base.toNat % 4096 = 0) :
    pageOf (base + off) = base + pageOf off := by
  apply BitVec.eq_of_toNat_eq
  rw [pageOf_toNat, BitVec.toNat_add, BitVec.toNat_add, pageOf_toNat]
  have hb := base.isLt; have ho := off.isLt
  omega

/-- The `ADRP` value at `pc = base + off` (`base` 4 KiB-aligned): `base + (pageOf off + disp)`. -/
theorem adrpU_page (o : Forms.AddressRelative.Operands) (u : UserRegs) (base off : BitVec 64)
    (hpc : u.pc = base + off) (h : base.toNat % 4096 = 0) :
    addrRelU true o u = base + (pageOf off + Forms.AddressRelative.displacement true o) := by
  have e : addrRelU true o u = pageOf u.pc + Forms.AddressRelative.displacement true o := rfl
  rw [e, hpc, pageOf_add base off h, BitVec.add_assoc]

end CertiFFI.Card.Rules.Release.Export.KitL1
