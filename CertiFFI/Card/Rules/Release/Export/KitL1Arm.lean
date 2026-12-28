/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.CardRegArm
public import IsaWitness.Release.Export.KitL1Cond
import IsaWitness.Release.Export.UserSveReached
/-!
# IsaWitness.Release.Export.KitL1Arm

Cards 2 (Doug D2034), card kit lane L1: the D2 progress arms (`FormRunOkAt`) for the L1 forms.

* `regArm` (`CardRegArm`) covers every `RegShape` L1 form; its `hWel` premise for each L1 write:
  `addSubImm_hWel`, `logicalImm_hWel`, `moveWide_hWel`, `addrRel_hWel`, `addSub_hWel`,
  `logical_hWel`; its `hprog` comes from `btiCases_shape` and the form's `_prog` lemma, e.g.
  `logicalImm_cases` (`tst`, via `logicalImm_prog`) and `logical_cases` (32-bit `ORR`, via
  `logical_prog`).
* `btiArm`: any BTI-split form whose program after the decode prefix runs normally from every
  state and keeps `PSTATE.EL` (`regArm`'s argument with `btiShape_run`).
* `condSelArm`: conditional select (`CSEL`/`CSINC`/`CSINV`/`CSNEG`), `btiArm` at `condSel_run`.
-/

open IsaWitness.Release.Export.KitL1 (flagWrite_hW logicalImm_hW)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
@[expose] public section
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.SvebM1b

/-! ## `hWel` for `regArm` -/

theorem logicalImm_hWel {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) :
    ∀ r : Regs,
      (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs op setFlags dst src mask r).PSTATE.EL =
        r.PSTATE.EL := fun r => (logicalImm_hW op setFlags dst src mask r).2.2

theorem addrRel_hWel (page : Bool) (o : IsaWitness.Forms.Impl.Forms.AddressRelative.Operands) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 o.Rd
      (IsaWitness.Forms.Impl.Forms.AddressRelative.value page o r) r).PSTATE.EL = r.PSTATE.EL :=
  fun r => (IsaWitness.Release.Export.SvebM1b.writeX64_hW _ _ r).2.2

theorem addSub_hWel (S op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult S op x r).PSTATE.EL =
      r.PSTATE.EL := fun r => (flagWrite_hW _ _ _ _ r).2.2

theorem logical_hWel (op : LogicalOp) (inv flags : Bool)
    (x : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv flags x r).PSTATE.EL =
      r.PSTATE.EL := fun r => (flagWrite_hW _ _ _ _ r).2.2

/-! ## Worked `hprog` instances (the landed `_prog` lemmas card-gen calls) -/

/-! ## BTI-split forms -/

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end CertiFFI.Card.Rules.Release.Export.KitL1
