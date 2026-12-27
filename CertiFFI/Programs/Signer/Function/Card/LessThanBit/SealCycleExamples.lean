/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleArms
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleStrict
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleZero
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Three
import CertiFFI.Programs.Signer.Interface.Facts

open OSWitness.Deploy.MemLink (sealPos)
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.GuardSample
open CertiFFI.Card.OS.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Programs.Signer.Runtime
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open WitnessR
set_option autoImplicit false
noncomputable section

/- Synthetic controls for the guard only. The two records are not
claimed to be adjacent hardware cycles or to execute the image. -/
private def obs (s : State) (pc : VA) : CycleObs :=
  ⟨{ SealPosWitness.emptyTrace with mem := s.mem },
   {s with regs := {s.regs with _PC := pc}},s⟩

private def step (s : State) (pc : VA) : RunStep := ⟨0,false,.cycle,(obs s pc).start,s⟩

private def steps (a s : State) := [step a 0,step s 4]

private def run (a s : State) : RealRun where
  init := a.mem
  start i := if i = 0 then some a else none
  states i := if i = 0 then [a,s] else []
  output := ([],[])

private def projection (a s : State) : CycleProj where
  obs x j := ([obs a 0,obs s 4].take (x.states 0).length)[j]?

private theorem sameMem (s : State) : s = {s with mem := s.mem} := rfl

private theorem records (a s : State) : ∀ j u, (steps a s)[j]? = some u → u.kind = .cycle →
    Recorded (projection a s) (run a s) (steps a s) j u := by
  intro j u hj _
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  change j < 2 at lt
  match j with
  | 0 => exact ⟨obs a 0,rfl,rfl,sameMem a⟩
  | 1 => exact ⟨obs s 4,rfl,rfl,rfl⟩
  | _+2 => omega

private abbrev base := lbW Facts.lessThanBitOff

private theorem clean : FrameSafe base Facts.sealOff (userSide launch) := by
  obtain ⟨reg,zero,eight⟩ := T3.bare_launch
  apply FrameSafe.unreadable
  · rw [reg]; exact zero
  · rw [reg]; exact eight

private theorem init (a s : State) (ha : FrameSafe base Facts.sealOff (userSide a)) : ∀ t, (run a s).start 0 = some t →
    FrameSafe base Facts.sealOff (userSide {t with mem := (run a s).init}) := by
  intro t ht
  change some a = some t at ht
  cases ht
  change FrameSafe _ _ (userSide {a with mem := a.mem})
  rw [← sameMem a]
  exact ha

private theorem safe (s : State) (r : VA) (hr : s = launch ∨ r = 4) :
    ∀ (j : Nat) (u : RunStep), (steps launch s)[j]? = some u → u.n = 0 → u.env = false →
      (∀ (m : Nat) (t : RunStep), m ≤ j → (steps launch s)[m]? = some t → t.kind = .cycle →
        t.pre.regs._PC ≠ r) → FrameSafe base Facts.sealOff (userSide u.post) := by
  intro j u hj _ _ prior
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  change j < 2 at lt
  match j with
  | 0 => exact clean
  | 1 =>
    rcases hr with rfl | rfl
    · exact clean
    · exact False.elim (prior 1 (step s 4) (Nat.le_refl _) rfl rfl rfl)
  | _+2 => omega

private def short (a : State) : RealRun :=
  {run a a with states := fun i => if i = 0 then [a] else []}

private theorem shortRecords (a s : State) :
    ∀ j u, [step a 0][j]? = some u → u.kind = .cycle →
      Recorded (projection a s) (short a) [step a 0] j u := by
  intro j u hj _
  match j with
  | 0 => cases hj; exact ⟨obs a 0,rfl,rfl,sameMem a⟩
  | _+1 => cases hj

private theorem shortInit (a : State) (ha : FrameSafe base Facts.sealOff (userSide a)) :
    ∀ t, (short a).start 0 = some t →
      FrameSafe base Facts.sealOff (userSide {t with mem := (short a).init}) :=
  init a a ha

/-- Both arms use the same projection, return PC and saved LR target.
The shorter run ends after the first post. The longer run reaches
a sealed user view at the second post. -/
example : sealPos (projection launch stR) 4 (short launch) = none ∧
    (∀ i s, prevState (short launch) 0 ((short launch).states 0) i = some s →
      ¬ Sealed base Facts.sealOff (userSide s)) ∧
    sealPos (projection launch stR) 4 (run launch stR) = some 1 ∧
    (∀ i s, i < [launch].length → prevState (run launch stR) 0 [launch] i = some s →
      ¬ Sealed base Facts.sealOff (userSide s)) := by
  have no : sealPos (projection launch stR) 4 (short launch) = none := by
    apply sealPos_eq_none_iff.mpr
    intro j c ob
    match j with
    | 0 => cases ob; exact (by decide : (0 : VA) ≠ 4)
    | _+1 => cases ob
  refine ⟨no,missGuard (shortRecords launch stR) (shortInit launch clean) ?_ rfl no,?_⟩
  · intro j u hj _ _ _
    match j with
    | 0 => cases hj; exact clean
    | _+1 => cases hj
  obtain ⟨n,hit,lt⟩ := actualMarker (records launch stR) (init launch stR clean) (safe stR 4 (.inr rfl)) rfl
    (i := 2) (s := stR) rfl (sealed_stR (by decide))
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨⟨c,ob,hpc⟩,_⟩ := sealPos_eq_some_iff.mp hit
    cases ob
    exact (by decide : (0 : VA) ≠ 4) hpc
  change n < 2 at lt
  have : n = 1 := by omega
  subst n
  exact ⟨hit,hitGuard (records launch stR) (init launch stR clean) (safe stR 4 (.inr rfl))
    (j := 1) (u := step stR 4) rfl rfl hit rfl⟩

example : sealPos ExcessSample.blank 4 (run launch stR) = none ∧
    ¬ (∀ i s, prevState (run launch stR) 0 ((run launch stR).states 0) i = some s →
      ¬ Sealed base Facts.sealOff (userSide s)) ∧
    ¬ Recorded ExcessSample.blank (run launch stR) (steps launch stR) 1 (step stR 4) := by
  refine ⟨sealPos_eq_none_iff.mpr (by intro i c h; cases h),?_,?_⟩
  · exact fun h => h 2 stR rfl (sealed_stR (by decide))
  · rintro ⟨c,ob,_⟩
    cases ob

/-- Test the strict endpoint only. The sole own post has a saved LR.
Extending the guard to that post would incorrectly reject this prefix. -/
example :
    (∀ i s, i < [stR].length → prevState (run launch stR) 0 [stR] i = some s →
      ¬ Sealed base Facts.sealOff (userSide s)) ∧
    ¬ (∀ i s, i ≤ [stR].length → prevState (run launch stR) 0 [stR] i = some s →
      ¬ Sealed base Facts.sealOff (userSide s)) := by
  refine ⟨?_,fun h => h 1 stR (Nat.le_refl _) rfl (sealed_stR (by decide))⟩
  apply (before_iff (seq := [step stR 0]) (main := 0) (j := 1) (run launch stR)
    (.inr ⟨0,step stR 0,rfl,rfl,rfl,rfl⟩)).mpr
  exact ⟨fun _ => init launch stR clean,by intro i u hi; omega⟩

/-- Only guard indexing is under test. A trailing environment action
leaves the sealed endpoint outside the guard. One more own action
moves it inside, even though the final own post is now clean. -/
example :
    let raw := [step stR 0, {step stR 0 with env := true}, step launch 4]
    let good := fun j => ∀ i s, i < (threadStates (raw.take j) 0).length →
      prevState (run launch stR) 0 (threadStates (raw.take j) 0) i = some s →
      ¬ Sealed base Facts.sealOff (userSide s)
    good 2 ∧ ¬ good 3 := by
  intro raw good
  constructor
  · apply (strict_iff (seq := raw) (main := 0) (run launch stR) 2).mpr
    intro m t lt h _ he
    rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
    · exact ⟨init launch stR clean,by intro i u hi; omega⟩
    · cases h
      cases he
  · intro h
    have checks := (strict_iff (seq := raw) (main := 0) (run launch stR) 3).mp h
    have bad := (checks 2 _ (by decide) rfl rfl rfl).2 0 _ (by decide) rfl rfl rfl
    exact bad.excludes (sealed_stR (by decide))

end
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.GuardSample
