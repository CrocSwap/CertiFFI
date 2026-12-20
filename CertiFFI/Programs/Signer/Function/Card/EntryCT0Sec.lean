/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
public import IsaWitness.ModelIface.Step.Export.TwoRunFetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.WalkCongr.EdscrHdeCore

/-!
# CT0 entry card: both entries have one secret set (D2783 review L3)

Under `CT0X`, the two states translate every VA alike: their walk registers agree (the registers
differ only in user content) and every walk reads public bytes only (`Policy.tables`), on which
memory agrees (`Low`). So the limb bytes of the second entry are exactly those of the first.
-/

@[expose] public section

namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open OSWitness.Linux

set_option autoImplicit false

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

variable {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs}

/-- The two entries share every translation configuration. -/
theorem CT0X.cfg_eq (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) (va : BitVec 64) :
    cfgAt s₁ va = cfgAt s₂ va :=
  CertiFFI.Card.Rules.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed
    (IsaWitness.ModelIface.Step.TwoRun.WalkCongr.walkRegsEqHDE_of_walkRegsEq
      (IsaWitness.ModelIface.Step.TwoRun.WalkCongr.walkRegsEq_of_userContentRegsEq X.content)) va

/-- The two entries translate alike: every walk of the first reads only public bytes. -/
theorem CT0X.translate_eq (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s₁ v = some c) (acc : Access) :
    translate c (memOf s₂) acc v = translate c (memOf s₁) acc v := by
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
  intro a ha i hi
  have hc' : cfgAt { s₁ with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s₁.regs none } v
      = some c :=
    (CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none s₁ v).trans hc
  have pub := X.policy.1.tables v c acc hc' a ha i hi
  have m := X.low.mem (a + i) pub
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?]
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?] at m
  rw [m]

/-- D2783 L3: the second entry's limb bytes are the first entry's secret set. -/
theorem CT0X.limbSec_eq (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    limbSec e₁.pa e₁.pb s₁ = limbSec e₂.pa e₂.pb s₂ := by
  rw [← X.pa, ← X.pb]
  funext p
  apply propext
  constructor
  · rintro ⟨v,hv,i,hi,c,hc,q,u,ho,hq⟩
    exact ⟨v,hv,i,hi,c,(X.cfg_eq _).symm.trans hc,q,u,by rw [X.translate_eq hc]; exact ho,hq⟩
  · rintro ⟨v,hv,i,hi,c,hc,q,u,ho,hq⟩
    have hc₁ := (X.cfg_eq _).trans hc
    exact ⟨v,hv,i,hi,c,hc₁,q,u,by rw [← X.translate_eq hc₁]; exact ho,hq⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
