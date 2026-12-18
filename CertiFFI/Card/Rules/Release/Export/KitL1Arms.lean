/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardRegArm
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
/-!
# IsaWitness.Release.Export.KitL1Arms

Cards 2 (Doug D2034), pipeline: D2 progress arms (`FormRunOkAt`) for the bitfield forms, from
`CardRegArm.regArm`. Each arm discharges `regArm`'s `hprog` with `guardedCases_shape` and the
form's `regProg` lemma (`bitfield_prog`), and `hWel` with `writeX64_hW` (the write is a
`writeX64`; see also `KitL1Bitfield.bitfield_hW`). What remains is the word's own data: its form,
fields, well-formedness, the BTI hypothesis and the S3 bundle.

* `ubfmArm`, `sbfmArm`, `bfmArm`: UBFM / SBFM / BFM (so LSL/LSR/ASR (immediate), UBFX, SBFX,
  BFI, BFXIL, UXT*/SXT*), at fields that are well formed with masks.
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardRegArm
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- A bitfield form's fields are not rejected before the BTI check when well formed with masks. -/
theorem bitfield_noReject (x : Forms.MaskImmediate.Fields)
    (hw : Forms.Bitfield.wrongFields x = false)
    (hm : (Forms.Bitfield.masks x).isSome = true) :
    Forms.Bitfield.rejectsBeforeBti x = false := by
  simp [Forms.Bitfield.rejectsBeforeBti, hw, hm]

/-- **UBFM arm** (LSL/LSR (immediate), UBFX, UXTB/UXTH). -/
theorem ubfmArm [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (u : State) (w : BitVec 32) (hcf : classifyForm w = some Forms.Bitfield.Ubfm.form)
    (x : Forms.MaskImmediate.Fields) (hx : Forms.Bitfield.Ubfm.encode x = w)
    (hw : Forms.Bitfield.wrongFields x = false)
    (hm : (Forms.Bitfield.masks x).isSome = true)
    (hbti : ∀ sF sX drawn, ReachExec u sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex sX.regs →
        btiFault s' = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c0 acc) :
    FormRunOkAt real inv u w :=
  CardRegArm.regArm I hI hcanon _ Forms.Bitfield.Ubfm.data rfl u w hcf _ _ _ _ _ x hx
    (guardedCases_shape _ _ _ _ x (bitfield_noReject x hw hm) _ _ _
      (bitfield_prog false true x hw hm) real)
    (fun r => (SvebM1b.writeX64_hW _ _ r).2.2) hbti hS4 H

/-- **SBFM arm** (ASR (immediate), SBFX, SBFIZ, SXTB/SXTH/SXTW). -/
theorem sbfmArm [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (u : State) (w : BitVec 32) (hcf : classifyForm w = some Forms.Bitfield.Sbfm.form)
    (x : Forms.MaskImmediate.Fields) (hx : Forms.Bitfield.Sbfm.encode x = w)
    (hw : Forms.Bitfield.wrongFields x = false)
    (hm : (Forms.Bitfield.masks x).isSome = true)
    (hbti : ∀ sF sX drawn, ReachExec u sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Bitfield.Sbfm.form.seeIndex sX.regs →
        btiFault s' = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c0 acc) :
    FormRunOkAt real inv u w :=
  CardRegArm.regArm I hI hcanon _ Forms.Bitfield.Sbfm.data rfl u w hcf _ _ _ _ _ x hx
    (guardedCases_shape _ _ _ _ x (bitfield_noReject x hw hm) _ _ _
      (bitfield_prog true true x hw hm) real)
    (fun r => (SvebM1b.writeX64_hW _ _ r).2.2) hbti hS4 H

/-- **BFM arm** (BFI, BFXIL). -/
theorem bfmArm [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (u : State) (w : BitVec 32) (hcf : classifyForm w = some Forms.Bitfield.Bfm.form)
    (x : Forms.MaskImmediate.Fields) (hx : Forms.Bitfield.Bfm.encode x = w)
    (hw : Forms.Bitfield.wrongFields x = false)
    (hm : (Forms.Bitfield.masks x).isSome = true)
    (hbti : ∀ sF sX drawn, ReachExec u sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Bitfield.Bfm.form.seeIndex sX.regs →
        btiFault s' = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c0 acc) :
    FormRunOkAt real inv u w :=
  CardRegArm.regArm I hI hcanon _ Forms.Bitfield.Bfm.data rfl u w hcf _ _ _ _ _ x hx
    (guardedCases_shape _ _ _ _ x (bitfield_noReject x hw hm) _ _ _
      (bitfield_prog false false x hw hm) real)
    (fun r => (SvebM1b.writeX64_hW _ _ r).2.2) hbti hS4 H

#print axioms ubfmArm
#print axioms sbfmArm
#print axioms bfmArm

end CertiFFI.Card.Rules.Release.Export.KitL1
end
