/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.InputFrame
public import IsaWitness.ModelIface.Arch.Export.CardArch
public import IsaWitness.ModelIface.Arch.Export.TagRead
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export

/-! A translated alias of a writable data byte has a working read
translation, even if it was observed through the fetch view. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State featureAt)
open IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
open IsaWitness.ModelIface
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

def UpperBlocked (s : State) : Prop :=
  ∀ v c, cfgAt s v = some c → v.getLsbD 55 = true → c.e0pd = true

variable {s : State} {v w : VA} {p : Nat}

theorem upperBlocked (rme : featureAt s.regs .FEAT_RME = false)
    (ctrl : IsaWitness.Std.Cycle.EL0E0pd1 s.regs) : UpperBlocked s := by
  intro v c cfg high
  obtain ⟨_, h⟩ := Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
  have r := Step.S3Straddle.Facts.el0_regime_e0pd1 rme h.regime ctrl
  exact Arch.S3Straddle.Facts.e0pd_upper_tcr (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg high r.1 r.2.1 r.2.2

private theorem readResult (h : el0ReadPA? s v = some p) :
    ∃ c u, cfgAt s v = some c ∧
      okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) = some (p,u) := by
  unfold el0ReadPA? at h
  cases e : cfgAt s v with
  | none => simp [e] at h
  | some c =>
    simp only [e,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨⟨a,u⟩,res,eq⟩ := h
    cases eq
    exact ⟨c,u,rfl,res⟩

private theorem resultOfView (tr : translated s v p) :
    ∃ c a u, cfgAt s v = some c ∧ okResult (translate c (memOf s) a v) = some (p,u) := by
  rcases tr with read | write | fetch
  · obtain ⟨c,u,h,e⟩ := readResult read
    exact ⟨c,_,u,h,e⟩
  · obtain ⟨c,u,h,e⟩ := readResult (el0ReadPA_of_el0WritePA s v write)
    exact ⟨c,_,u,h,e⟩
  · unfold el0FetchPA? at fetch
    cases e : cfgAt s v with
    | none => simp [e] at fetch
    | some c =>
      simp only [e,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at fetch
      obtain ⟨⟨a,u⟩,res,eq⟩ := fetch
      cases eq
      exact ⟨c,_,u,rfl,res⟩

theorem UpperBlocked.low (h : UpperBlocked s) (tr : translated s v p) :
    v.getLsbD 55 = false := by
  obtain ⟨c,a,u,cfg,ok⟩ := resultOfView tr
  apply Bool.eq_false_iff.mpr
  intro hi
  simp [translate,h v c cfg hi,okResult] at ok

theorem readAlias (low : UpperBlocked s) (tag : TagAlias v w)
    (write : IsaWitness.Std.Leak.el0WritePA? s v = some p) (tr : translated s w p) :
    el0ReadPA? s w = some p := by
  have lv := low.low (v := v) (.inr (.inl write))
  have lw := low.low tr
  obtain ⟨c,u,cfg,x⟩ := readResult (el0ReadPA_of_el0WritePA s v write)
  obtain ⟨d,b,z,dg,y⟩ := resultOfView tr
  have same := Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s v w (lw.trans lv.symm)
  rw [same,cfg] at dg
  cases dg
  have bits : c.iaBits ≤ 56 := by
    have := Arch.S3Straddle.Facts.txsz_ge_12 (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
    unfold Cfg.iaBits; omega
  have e := lowTagRead bits lv lw tag x y
  unfold el0ReadPA?
  simp only [same,cfg,Option.bind_eq_bind,Option.bind_some,e,x,pure]

/-- Low addresses use the same top-byte-ignore mode. No page table or
physical address is compared between the two states. -/
def TagMode (s t : State) : Prop :=
  ∀ (v : VA) c d, v.getLsbD 55 = false → cfgAt s v = some c → cfgAt t v = some d →
    c.tbi = d.tbi

theorem TagMode.symm {t : State} (h : TagMode s t) : TagMode t s :=
  fun v c d lo hv hw => (h v d c lo hw hv).symm

private theorem bits56 {c : Cfg} (cfg : cfgAt s v = some c) : c.iaBits ≤ 56 := by
  have := Arch.S3Straddle.Facts.txsz_ge_12 (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
  unfold Cfg.iaBits
  omega

theorem TagMode.readOther {t : State} {q : Nat}
    (mode : TagMode s t) (lo : UpperBlocked s) (tag : TagAlias v w)
    (write : IsaWitness.Std.Leak.el0WritePA? s v = some p) (tr : translated s w p)
    (other : IsaWitness.Std.Leak.el0WritePA? t v = some q) :
    el0ReadPA? t w = some q := by
  have lv := lo.low (v := v) (.inr (.inl write))
  have lw := lo.low tr
  obtain ⟨c,u,cfg,x⟩ := readResult (el0ReadPA_of_el0WritePA s v write)
  obtain ⟨d,z,dg,y⟩ := readResult (el0ReadPA_of_el0WritePA t v other)
  have same := Arch.S3Straddle.Facts.cfgAt_sameVARange
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) t v w (lw.trans lv.symm)
  cases h : d.tbi with
  | false =>
    have off := (mode v c d lv cfg dg).trans h
    obtain ⟨c',a,b,cfg',res⟩ := resultOfView tr
    rw [Arch.S3Straddle.Facts.cfgAt_sameVARange
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s v w (lw.trans lv.symm),cfg] at cfg'
    cases cfg'
    unfold TagAlias at tag
    rw [Nat.mod_eq_of_lt (canonicalLow (bits56 cfg) off lv x),
      Nat.mod_eq_of_lt (canonicalLow (bits56 cfg) off lw res)] at tag
    rw [← BitVec.eq_of_toNat_eq tag]
    exact el0ReadPA_of_el0WritePA t v other
  | true =>
    have eq := IsaWitness.ModelIface.Arch.Export.CardArch.tagInsensitive' d (memOf t) ⟨false,true,false,true⟩ v w (bits56 dg) h
      (by simp) (by apply BitVec.eq_of_toNat_eq; simpa only [BitVec.toNat_setWidth,TagAlias] using tag)
    unfold el0ReadPA?
    simp only [same,dg,Option.bind_eq_bind,Option.bind_some,eq,y,pure]

theorem UpperBlocked.none (h : UpperBlocked s) (hi : v.getLsbD 55 = true) :
    userMem s v = none := by
  unfold userMem el0ReadByte?
  cases cfg : cfgAt s v with
  | none => rfl
  | some c => simp [translate,h v c cfg hi,okResult]

end CertiFFI.Card.Interrupt
end
