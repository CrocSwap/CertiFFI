/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness

public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CT0AluCard
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release.TwoRun.AluWord (AluBase aluBase_stepInv)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.AluWordWitness (aluBase_stK)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.AluProjection
set_option autoImplicit false

private theorem view : ViewKeep (stK true) (stK true) := viewKeep_sameRegs rfl rfl
private theorem inv : AluStepInv AluBase 0 := AluStepInv.ofInt (aluBase_stepInv _)

theorem viewJoint : ∃ s t, ViewKeep s t := ⟨_, _, view⟩
theorem viewInternal : ∃ s t, CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.ViewKeep s t :=
  ⟨_, _, view.toInt⟩
theorem sep : ∃ s t, ViewKeep s t ∧ IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s :=
  ⟨_, _, view, readDescDisjoint_stK true⟩
theorem fetch : ∃ s t, ViewKeep s t ∧ ∃ x, (Translate.el0FetchPA? s x).isSome :=
  ⟨_, _, view, _, (codeByte_stK true 128 (by decide) (by decide)).2⟩
theorem leaf : ∃ s t, ViewKeep s t ∧ ∃ x, ReadReadyView.NormalLeaf s x :=
  ⟨_, _, view, _, normalLeaf_stK true 8 (by decide)⟩
theorem code : ∃ s t, ViewKeep s t ∧ ∃ pc b0 b1 b2 b3, CodeFetchView.CodeAtPC s pc b0 b1 b2 b3 :=
  ⟨_, _, view, _, _, _, _, _, LineCertS3.codeAt0⟩

theorem invJoint : ∃ I d, AluStepInv I d := ⟨_, _, inv⟩
theorem invInternal : ∃ I d, IsaWitness.Release.TwoRun.AluWord.AluStepInv I d :=
  ⟨AluBase, 0, aluBase_stepInv _⟩
theorem occupied : ∃ I d, AluStepInv I d ∧ ∃ s, I s :=
  ⟨_, _, inv, _, aluBase_stK true⟩
theorem see : ∃ I d, AluStepInv I d ∧ ∃ (_ : Int) (s : State), I s :=
  ⟨_, _, inv, -1, _, aluBase_stK true⟩
theorem wx : ∃ I d, AluStepInv I d ∧ ∃ (_ : BitVec 64) (s : State), I s :=
  ⟨_, _, inv, 1, _, aluBase_stK true⟩
theorem viewFields : ∃ s t : State,
    (∀ x, Translate.cfgAt t x = Translate.cfgAt s x) ∧
    (∀ x, Translate.el0ReadPA? t x = Translate.el0ReadPA? s x) ∧
    (∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? s x) ∧
    (∀ (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8), CodeAtPC s pc b0 b1 b2 b3 →
    CodeAtPC t pc b0 b1 b2 b3) ∧
    (∀ x, NormalLeaf s x → NormalLeaf t x) ∧
    (∀ x, (Translate.el0FetchPA? s x).isSome → (Translate.el0FetchPA? t x).isSome) ∧
    (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s →
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint t) :=
  ⟨_, _, view.cfg, view.readPA, view.readByte, view.code, view.leaf, view.fetch, view.sep⟩

theorem invFields : ∃ (I : State → Prop) (d : BitVec 5),
    (SInvOccIndep I) ∧
    (∀ (v : Int) (s : State), I s → I { s with regs := Register.SEE.set v s.regs }) ∧
    (∀ (v : BitVec 64) (s : State), I s →
    I { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs }) ∧
    (∀ s, I s → Debug.UserCtx s) ∧
    (∀ s, I s → Debug.Off s) ∧
    (∀ s, I s → s.regs.PSTATE.BTYPE = 0#2) ∧
    (∀ s, I s → ImplementationParametersWellFormed s.regs) ∧
    (∀ s, I s → CensusReady s.regs) :=
  ⟨_, _, inv.occ, inv.see, inv.wx, inv.user, inv.off, inv.btype, inv.impl, inv.census⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.AluProjection
