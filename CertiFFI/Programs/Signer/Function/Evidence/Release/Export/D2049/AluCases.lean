/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness

public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CT0AluCard
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release.TwoRun.AluWord (AluBase aluBase_stepInv)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness (aluBase_stK)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness (st0 see_st0)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.AluCases
set_option autoImplicit false

theorem same : ∃ s t : State, t.regs = s.regs ∧ t.mem = s.mem :=
  ⟨stK true, stK true, rfl, rfl⟩

theorem mem : ∃ s t : State, t.mem = s.mem := ⟨stK true, stK true, rfl⟩

theorem keepAll : ∃ pf : Loc → Bool, ∀ l, (∀ i, l ≠ Loc.gpr i) → pf l = true :=
  ⟨fun _ => true, fun _ _ => rfl⟩

theorem w_add : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (pub : List Loc) (_ : Nat → Prop) (R I : State → Prop) (x : Impl.Forms.AddSubShift.Fields),
    Impl.Forms.AddSubShift.bad x = false ∧
    Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
    ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intro real sr laws
  refine ⟨[Loc.field .FeatureImpl, Loc.field ._PC], (· < 4096), (· = st0 true), AluBase,
    ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩, by decide +kernel, by decide, by decide,
    AluStepInv.ofInt (aluBase_stepInv _), ?_⟩
  intro s hs
  subst s
  exact see_st0 true

theorem w_and : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (pub : List Loc) (_ : Nat → Prop) (R I : State → Prop) (x : Impl.Forms.LogicalShift.And.Fields),
    Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) = false ∧
    Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
    ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intro real sr laws
  refine ⟨[Loc.field .FeatureImpl, Loc.field ._PC], (· < 4096), (· = st0 true), AluBase,
    ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩, by decide +kernel, by decide, by decide,
    AluStepInv.ofInt (aluBase_stepInv _), ?_⟩
  intro s hs
  subst s
  exact see_st0 true

theorem w_bic : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (pub : List Loc) (_ : Nat → Prop) (R I : State → Prop) (x : Impl.Forms.LogicalShift.Bic.Fields),
    Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) = false ∧
    Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
    ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intro real sr laws
  refine ⟨[Loc.field .FeatureImpl, Loc.field ._PC], (· < 4096), (· = st0 true), AluBase,
    ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩, by decide +kernel, by decide, by decide,
    AluStepInv.ofInt (aluBase_stepInv _), ?_⟩
  intro s hs
  subst s
  exact see_st0 true

theorem w_orn : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (pub : List Loc) (_ : Nat → Prop) (R I : State → Prop) (x : Impl.Forms.LogicalShift.Orn.Fields),
    Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) = false ∧
    Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
    ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intro real sr laws
  refine ⟨[Loc.field .FeatureImpl, Loc.field ._PC], (· < 4096), (· = st0 true), AluBase,
    ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩, by decide +kernel, by decide, by decide,
    AluStepInv.ofInt (aluBase_stepInv _), ?_⟩
  intro s hs
  subst s
  exact see_st0 true

theorem w_orr : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (pub : List Loc) (_ : Nat → Prop) (R I : State → Prop) (x : Impl.Forms.LogicalShift.Orr.Fields),
    Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false ∧
    Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
    ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intro real sr laws
  refine ⟨[Loc.field .FeatureImpl, Loc.field ._PC], (· < 4096), (· = st0 true), AluBase,
    ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩, by decide +kernel, by decide, by decide,
    AluStepInv.ofInt (aluBase_stepInv _), ?_⟩
  intro s hs
  subst s
  exact see_st0 true

theorem w_ubfm : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (pub : List Loc) (_ : Nat → Prop) (R I : State → Prop) (x : Impl.Forms.MaskImmediate.Fields),
    Impl.Forms.Bitfield.wrongFields x = false ∧
    (Impl.Forms.Bitfield.masks x).isSome = true ∧
    Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ AluStepInv I x.Rd ∧
    ∀ s, R s → Register.SEE.get s.regs = -1 := by
  intro real sr laws
  refine ⟨[Loc.field .FeatureImpl, Loc.field ._PC], (· < 4096), (· = st0 true), AluBase,
    ⟨1#1, 1#1, 63#6, 63#6, 8#5, 0#5⟩, by decide +kernel, by decide +kernel, by decide, by decide,
    AluStepInv.ofInt (aluBase_stepInv _), ?_⟩
  intro s hs
  subst s
  exact see_st0 true

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.AluCases
