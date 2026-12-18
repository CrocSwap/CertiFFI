/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRegForm
public import IsaWitness.Forms.Export
/-!
# IsaWitness.Release.Export.KitL1Prog

Card kit lane L1 (Doug D1999), piece P1: the case programs of the immediate ALU forms as
`regProg` (one `setRegs` of a register function after the draw counters), so `regForm_gpr` and
its kin apply to them. Generic (no program names), at the form's own non-raising fields.

* `logicalImm_prog`: `AND`/`ORR`/`EOR`/`ANDS` (immediate), at a well-formed width with masks.
* `moveWide_prog`: `MOVZ`/`MOVN`/`MOVK`, at non-`bad` fields.
* `addSubImm_prog`: `ADD`/`ADDS`/`SUB`/`SUBS` (immediate), every field.
* `addrRel_prog`: `ADR`/`ADRP` (the value reads `_PC`).
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl

set_option autoImplicit false

/-- Logical (immediate): the program at a well-formed width with masks. -/
theorem logicalImm_prog (op : LogicalOp) (setFlags : Bool) (x : Forms.MaskImmediate.Fields)
    (hw : Forms.LogicalImm.wrongWidth x = false)
    (hm : (Forms.LogicalImm.masks x).isSome = true) :
    (Forms.LogicalImm.execSpec op setFlags).prog x =
      SvebM1b.regProg [3943]
        (Forms.LogicalImm.resultRegs op setFlags x.Rd x.Rn
          ((Forms.LogicalImm.masks x).get hm).1)
        (Forms.LogicalImm.resultFootprint setFlags x.Rd) := by
  simp only [Forms.LogicalImm.execSpec,
    Forms.LogicalImm.execProg, hw, Bool.false_eq_true, ↓reduceIte,
    SvebM1b.regProg]
  split
  · rename_i h
    simp [h] at hm
  · rename_i wm tm h
    have hg : (Forms.LogicalImm.masks x).get hm = (wm, tm) := by simp [h]
    rw [hg]; rfl

/-- Move wide (immediate): the program at non-`bad` fields. -/
theorem moveWide_prog (op : MoveWideOp) (x : Forms.MoveWide.Fields)
    (hbad : Forms.MoveWide.bad x = false) :
    (Forms.MoveWide.execSpec op).prog x =
      SvebM1b.regProg [4658] (Forms.MoveWide.writeResult op x)
        (Forms.MoveWide.footprint x) := by
  simp [Forms.MoveWide.execSpec,
    Forms.MoveWide.execProg, hbad, SvebM1b.regProg]; rfl

/-- Add/sub (immediate), `S` = set flags, `op` = subtract: the program (no raising fields). -/
theorem addSubImm_prog (S op : Bool) (x : Forms.AddSubImm.Fields) :
    (Forms.AddSubImm.execSpec S op).prog x =
      SvebM1b.regProg [3921, 3922, 3923] (Forms.AddSubImm.writeResult S op x)
        (Forms.AddSubImm.resultFootprint S x) := by
  rfl

/-- `ADR`/`ADRP`: the program writes `Rd` from `_PC` (page-aligned for `ADRP`). -/
theorem addrRel_prog {F : Type} (page : Bool)
    (operands : F → Forms.AddressRelative.Operands) (x : F) :
    (Forms.AddressRelative.execSpec page operands).prog x =
      SvebM1b.regProg []
        (fun r => Forms.AddSubShift.writeX64 (operands x).Rd
          (Forms.AddressRelative.value page (operands x) r) r)
        (GprResult.footprint (operands x).Rd) := by
  rfl

end CertiFFI.Card.Rules.Release.Export.KitL1
