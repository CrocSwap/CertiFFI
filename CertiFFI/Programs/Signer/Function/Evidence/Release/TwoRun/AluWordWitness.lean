/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.AluWord
public import CertiFFI.Card.Rules.Release.TwoRun.PubFilter
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness

/-! # `Release.TwoRun.AluWordWitness`: D2049 witnesses for E-alu, E-frame and E-pub

At the CT0 example state `stK k` (`LtbCt0Witness`) the readiness base holds; after the step-start
`SEE` reset it holds with `SEE = -1`. With the card word `ornX` (`0xaa29010c`, word 2) whose fields
pass the check and the public set `cyclePubE ++ [InGuardedPage]` (E-pub at the identity filter),
every binder of `aluWord_orn` is met at one state (`aluWord_orn_nonvacuous`). -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness IsaWitness.Release.TwoRun.AluWord
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
set_option autoImplicit false

theorem aluBase_stK (k : Bool) : AluBase (stK k) :=
  have h := retDecodeNoErr_nonvacuous k
  have u := (decodeNoErr_nonvacuous k).1
  ⟨h.2.1.user, h.2.1.off, h.2.2.1, u.implementationParameters, u.census⟩

/-- The step-start state of the example. -/
noncomputable def st0 (k : Bool) : State :=
  { stK k with regs := Register.SEE.set (-1) (stK k).regs }

theorem aluBase_st0 (k : Bool) : AluBase (st0 k) :=
  (aluBase_stepInv 0#5).see (-1) _ (aluBase_stK k)

theorem see_st0 (k : Bool) : Register.SEE.get (st0 k).regs = -1 := by
  rfl

/-- E-pub at the identity filter, a real public set. -/
theorem pub_ok : CyclePubOK ((cyclePubE ++ [Loc.bBool .InGuardedPage]).filter (fun _ => true)) :=
  IsaWitness.Release.TwoRun.PubFilter.cyclePubOK_filterE _ (fun _ h => by cases h)

/-- All of `aluWord_orn`'s binders at once: the card word, the field check, a real public set
containing `FeatureImpl` and `PC`, the record at the base, and a start state satisfying `I ∧ R`. -/
theorem aluWord_orn_nonvacuous (k : Bool) :
    Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands ornX) = false ∧
    Loc.field .FeatureImpl ∈ (cyclePubE ++ [Loc.bBool .InGuardedPage]) ∧
    Loc.field ._PC ∈ (cyclePubE ++ [Loc.bBool .InGuardedPage]) ∧
    AluStepInv AluBase ornX.Rd ∧
    (AluBase (st0 k) ∧ Register.SEE.get (st0 k).regs = -1) :=
  ⟨(decodeNoErr_nonvacuous k).2.2.2.1, by decide, by decide, aluBase_stepInv _,
    aluBase_st0 k, see_st0 k⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness
