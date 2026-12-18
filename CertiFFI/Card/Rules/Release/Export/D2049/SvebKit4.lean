/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebRetArm
public import CertiFFI.Card.Rules.Release.Export.SvebUserKeptProj
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.SveV1.Step
/-!
# IsaWitness.Release.Export.D2049.SvebKit4: D2049 joint witnesses (Doug D2189), batch 4

`UserKept` frames (reflexive), footprint membership, `logical`/`sub`/`addAsr` field shapes,
bitfield masks, and the ambient-restore / end-frame agreement hypotheses.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.U
open CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit4
set_option autoImplicit false

theorem w_userKept : ∃ A B : ArmFull.Regs, CertiFFI.Card.Rules.Release.Export.SvebM1b.UserKept A B :=
  ⟨default, default, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem w_gpr_avoids_ambient : ∃ (_ : Fin 31) (y : IsaWitness.Std.Loc),
    y ∈ IsaWitness.Std.CycleAmbient :=
  ⟨0, _, List.mem_cons_self⟩

theorem w_gpr_avoids_endFp : ∃ (_ : Fin 31) (y : IsaWitness.Std.Loc),
    y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp :=
  ⟨0, _, List.mem_cons_self⟩

theorem w_gpr_of_projRegs : ∃ s t : IsaWitness.Std.State,
    IsaWitness.Std.UserView.projRegs t = IsaWitness.Std.UserView.projRegs s :=
  ⟨default, default, rfl⟩

theorem w_gpr_of_ambient : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
    ∃ a b : ArmFull.Regs, IsaWitness.Std.Footprint.restore IsaWitness.Std.CycleAmbient a b = a :=
  ⟨inferInstance, default, default, by
    haveI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
    exact IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts.restore_self
      (hMF := IsaWitness.ModelIface.Step.StepFacts.ModelFacts_ForArch) _ _⟩

theorem w_gpr_of_endAgree : ∃ A B : ArmFull.Regs, ∀ l : IsaWitness.Std.Loc,
    (∀ y : IsaWitness.Std.Loc, y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp → y.overlaps l = false) →
      IsaWitness.Std.Agree [l] A B :=
  ⟨default, default, fun _ _ => CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_refl _ _⟩

/-- `ORR X0, X1, X2`. -/
def orr : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands := ⟨1#1, 0#5, 1#5, 2#5, 0#2, 0#6⟩

theorem w_logical_hW : ∃ (_ : ArmFull.LogicalOp) (_ : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands),
    o.sf = 1#1 ∧ o.shift = 0#2 ∧ o.imm6 = 0#6 :=
  ⟨.LogicalOp_ORR, false, orr, rfl, rfl, rfl⟩

theorem w_logical_hWg : ∃ (_ : ArmFull.LogicalOp) (_ : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands),
    o.sf = 1#1 ∧ o.shift = 0#2 ∧ o.imm6 = 0#6 ∧ o.Rd.toNat ≠ 31 ∧ o.Rn.toNat < 31 ∧
      o.Rm.toNat < 31 :=
  ⟨.LogicalOp_ORR, false, orr, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem w_sub_hWg : ∃ x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields,
    x.sf = 1#1 ∧ x.shift = 0#2 ∧ x.imm6 = 0#6 ∧ x.Rd.toNat ≠ 31 ∧ x.Rn.toNat < 31 ∧
      x.Rm.toNat < 31 :=
  ⟨⟨1#1, 0#2, 2#5, 0#6, 1#5, 0#5⟩, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem w_addAsr_hWg : ∃ x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields,
    x.sf = 1#1 ∧ x.shift = 2#2 ∧ x.imm6 = 63#6 ∧ x.Rd.toNat ≠ 31 ∧ x.Rn.toNat < 31 ∧
      x.Rm.toNat < 31 :=
  ⟨⟨1#1, 2#2, 2#5, 63#6, 1#5, 0#5⟩, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem w_kit_bitfield_prog : ∃ (_ _ : Bool) (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields),
    IsaWitness.Forms.Impl.Forms.Bitfield.wrongFields x = false ∧
      (IsaWitness.Forms.Impl.Forms.Bitfield.masks x).isSome = true :=
  ⟨false, true, CertiFFI.Card.Rules.Release.Export.SvebM1b.U.ux, by decide +kernel, by decide +kernel⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit4
