/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitL1ValDefs
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Prog
/-!
# IsaWitness.Release.Export.KitL1Val

Card kit lane L1 (Doug D1999), piece P4: per-form write packages for `regForm_user` /
`regForm_nzcv`. For each form, at every field (no per-word side condition beyond the form's own):
`hW` (PC, `__BranchTaken`, EL kept), `hWg` (the GPR write, as a value over the user view),
`hWf` (the flags: set from the result with `S`, kept without), `hK` (`SP_EL0`, the vector file,
`FPCR`, `FPSR`, TLS kept, when the write does not target SP).

* destination/flag writes: `writeDst_*`, `writeX64_gprA`/`writeX64_kept` (`31` discards),
  `flagWrite_*` (`writeX64` after an optional `setNZCV`), `userNZCV` (the user view's flags as
  `setNZCV`'s argument), `userNZCV_bits`, `projRegs_nzcv`, `hWf_keep` (a `PSTATE`-keeping write
  meets `hWf` with `G = userNZCV`: the flag-free forms keep N/Z/C/V);
* GPR-only values: `gprVec` (the user view's GPRs as a GPR file), `hWg_of_gpr` (a GPR-file
  `hWg` gives `regForm_user`'s), `rd64G`/`rd32G`, `onGpr` (a register file with only the GPRs
  set; the shifted forms' results read nothing else: `addSub_onGpr`, `logical_onGpr`, `rfl`);
* ADD/SUB (immediate): `addSubImmU` (over the user view: `Rn = 31` reads SP), `addSubImm_result`,
  `addSubImm_hW`, `addSubImm_hWg`, `addSubImm_hWf` (`S`), `addSubImm_hWf_keep` (no `S`),
  `addSubImm_hK` (unless `Rd = 31` without `S`, which writes SP);
* MOVZ/MOVN/MOVK: `moveWideG`, `moveWide_hWg`, `moveWide_hW`, `moveWide_kept`;
* ADR/ADRP: `addrRelU` (from the instruction's own PC), `addrRel_hWg`;
* logical (immediate): `logicalImmG`, `logicalImm_hWg`, `logicalImm_hW`, `logicalImm_hWf`,
  `logicalImm_kept`;
* shifted-register ADD/SUB and logical, any shift amount and width: `addSub_hWgA`,
  `addSub_hWf_keep`, `addSub_hWf`, `logical_hWgA`, `logical_hWf_keep`, `logical_hWf`.

The explicit bit-level values (`AddWithCarry` sums and flags, 32-bit zero-extension, shifts) are
P5.
-/

open IsaWitness.Release.Export.KitL1 (rd32G)
@[expose] public noncomputable section
open IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
set_option autoImplicit false

/-! ## Destination and flag writes -/

/-! ## ADD/SUB (immediate) -/

/-! ## GPR-only values -/

theorem rd32_G (n : BitVec 5) (r : Regs) : Forms.AddSubShift.rd32 n r = rd32G n r.gpr := rfl

/-! ## `writeX64` (no SP target: `31` discards) -/

/-! ## MOVZ / MOVN / MOVK -/

/-! ## ADR / ADRP -/

/-! ## Logical (immediate) -/

/-! ## Shifted-register ADD/SUB and logical (any shift, any width) -/

private theorem setNZCV_kept (f : BitVec 4) (r : Regs) :
    (Forms.AddSubImm.setNZCV f r).gpr = r.gpr ∧ (Forms.AddSubImm.setNZCV f r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.AddSubImm.setNZCV f r) = Register.__BranchTaken.get r ∧
      (Forms.AddSubImm.setNZCV f r).PSTATE.EL = r.PSTATE.EL ∧
      (Forms.AddSubImm.setNZCV f r).SP_EL0 = r.SP_EL0 ∧ (Forms.AddSubImm.setNZCV f r)._Z = r._Z ∧
      (Forms.AddSubImm.setNZCV f r).FPCR = r.FPCR ∧ (Forms.AddSubImm.setNZCV f r).FPSR = r.FPSR ∧
      (Forms.AddSubImm.setNZCV f r).bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.AddSubImm.setNZCV f r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CertiFFI.Card.Rules.Release.Export.KitL1
