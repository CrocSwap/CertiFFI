/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Memory
public import CertiFFI.Card.Interrupt.ReadFrame
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
import IsaWitness.Cycle.Export.UserReadMap

/-! A walk may change the byte value. A readable low address retains its backing. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint readPA_before)
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
set_option autoImplicit false

variable {s t : State} {x : VA}

private theorem sameRead (e : Step.Hop s t) (p : (el0ReadByte? s x).isSome) :
    el0ReadPA? t x = el0ReadPA? s x := by
  cases cfg : cfgAt s x with
  | none => simp [el0ReadByte?, cfg] at p
  | some c =>
    cases ok : okResult (translate c (memOf s) ⟨false,true,false,true⟩ x) with
    | none => simp [el0ReadByte?, cfg, ok] at p
    | some r =>
      have h := IsaWitness.Release.Export.SvebCycleTaken.data_ok_of_taken e.1 cfg (by rw [ok]; rfl)
      obtain ⟨⟨pa,u⟩,eq⟩ := Option.isSome_iff_exists.mp h
      have hit : el0ReadPA? t x = some pa := by
        simp only [el0ReadPA?, e.2 x, cfg, Option.bind_eq_bind, Option.bind_some, eq]
        rfl
      exact hit.trans (readPA_before e.1 (e.2 x) hit).symm

private theorem separated (h : ReadDescDisjoint s) : Separated s :=
  fun v a _ pa c cfg d hd i hi => h v v c a cfg pa d hd i hi

theorem Walks.readPresent (w : Walks s t) (dis : ReadDescDisjoint s) (low : Untagged x)
    (p : (el0ReadByte? s x).isSome) : (el0ReadByte? t x).isSome := by
  suffices ReadDescDisjoint t ∧ (el0ReadByte? t x).isSome from this.2
  induction w with
  | refl => exact ⟨dis,p⟩
  | @snoc b d _ e ih =>
    obtain ⟨sep,old⟩ := ih
    have next := SvebViewKeep.readDesc_of_taken e.1 e.2 sep
    refine ⟨next,?_⟩
    have same := sameRead e old
    change (userMem b x).isSome at old
    change (userMem d x).isSome
    rw [rawRead (separated sep) low.low] at old
    rw [rawRead (separated next) low.low,same]
    cases pa : el0ReadPA? b x with
    | none => rw [pa] at old; cases old
    | some a =>
      rw [pa] at old
      simp only [Option.bind_some] at old ⊢
      split at old
      · cases old
      · rename_i io
        rw [if_neg io]
        exact SvebViewKeep.dom_of_taken e.1 a old

end CertiFFI.Card.Walk
end
