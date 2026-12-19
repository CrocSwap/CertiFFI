/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunReturn

/-! Return invariants and the SPE-only branch profile predicate. -/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- SPE off and BRBE not implemented, with `ProfInv`. -/
def ProfOffInvF (r : Regs) : Prop :=
  ProfInv r ∧ SpeOffR r ∧ featureAt r .FEAT_BRBE = false

/-- The SPE branch-profiling call. -/
def isSpeProf : {α : Type} → Call α → Bool
  | _, .profile (.speBranch ..) => true
  | _, _ => false

/-- An SPE branch-profiling call. -/
def SpeProf {α : Type} (c : Call α) : Prop := isSpeProf c = true

/-- Two-run fact for the SPE branch-profiling call at `L`. -/
def SpeProfilePair (er : Event → Event) (L : Lab) : Prop :=
  ∀ {α : Type} (c : Call α), SpeProf c → PairM er L L L Eq c.run c.run

/-- `QuietPB` with the profiling calls restricted to `SPEBranch`. -/
inductive QuietPBS (I : Regs → Prop) : Prog → Prop where
  | done : QuietPBS I .done
  | setRegs {g fp k} : QuietPBS I k → QuietPBS I (.setRegs g fp k)
  | bump {site k} : QuietPBS I k → QuietPBS I (.bump site k)
  | skip {ks k} : QuietPBS I k → QuietPBS I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, QuietPBS I (k v)) → QuietPBS I (.peek f k)
  | test {c t e} : QuietPBS I t → QuietPBS I e → QuietPBS I (.test c t e)
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → QuietPBS I e →
      QuietPBS I (.test c t e)
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → QuietPBS I t →
      QuietPBS I (.test c t e)
  | raise {e} : QuietPBS I (.raise e)
  | chooseBits {site n k} : (∀ v, QuietPBS I (k v)) → QuietPBS I (.choose site (.bits n) k)
  | profile {α} {c : State → Call α} {k} : (∀ s, SpeProf (c s)) →
      (∀ v, QuietPBS I (k v)) → QuietPBS I (.call c k)

/-- `RetWord.RetStepInv` with `ProfOffInvF` in place of `ProfOffInv`. -/
structure RetStepInvF (I : State → Prop) : Prop where
  «keep» : ∀ s t, I s → RetWord.RetFrame s t → I t
  ready : ∀ s, I s → StepReady s
  prof : ∀ s, I s → ProfOffInvF s.regs
  impl : ∀ s, I s → ImplementationParametersWellFormed s.regs
  census : ∀ s, I s → CensusReady s.regs

end CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
