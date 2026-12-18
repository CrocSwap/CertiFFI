/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ExcCallOk
public import IsaWitness.ModelIface.Arch.Export.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
/-!
# Profiling calls on the cycle's own paths (`CallOkUnder … .profile`)

At a call site with `ExcCtx` (so `Debug.Off` and `UserCtx`), every profiling operation (SPE/BRBE
on a taken branch, the SPE load/store sample, the data-address record, PMU events, SPE on ISB)
returns normally (`S3ProfileOff.Facts.profileOff`: `Quiet`, changing no register outside
`CycleAmbient`) and keeps `EDSCR` (`call_profile_readinessDebug_of_off`). So its write footprint
is `CycleAmbient` without `EDSCR` (`profileWs`), for any call scope.

`profileWs ≠ []`: the PMU accumulator, SPE sample scratch state and BRBE/last-branch flags really
are written, so a card's "unchanged" claim over a profiling call excludes that ambient. It is
invisible at EL0 under the observation model (`PerfUserHidden`; `pmuUserOff` in `userPcall`).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
namespace CertiFFI.Card.Rules.Release.Export.ProfileCallOk
open IsaWitness.Std IsaWitness.Std.Cycle.Proof CertiFFI.Card.Rules.Release.Export.ExcCallOk
open IsaWitness.ModelIface.Arch.S3ProfileOff
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- `CycleAmbient` without `EDSCR` (its head): what a profiling call may write under `Debug.Off`. -/
def profileWs : List Loc := CycleAmbient.tail

theorem cycleAmbient_cons : CycleAmbient = .bBitVec_32 ._EDSCR :: profileWs := rfl

/-- Copying an equal `EDSCR` changes nothing. -/
theorem edscr_copy_eq {s t : Regs} (h : t.bank_BitVec_32 ._EDSCR = s.bank_BitVec_32 ._EDSCR) :
    (Loc.bBitVec_32 ._EDSCR).copy s t = t := by
  have : RegMap.set t.bank_BitVec_32 ._EDSCR (s.bank_BitVec_32 ._EDSCR) = t.bank_BitVec_32 := by
    funext k'; simp only [RegMap.set]; split <;> simp_all
  simp only [Loc.copy, this]

/-- Every profiling operation at an `ExcCtx` call site: never an error, and only `profileWs`
written. -/
theorem callOk_profile (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s) : IsaWitness.Std.Cycle.CallOkUnder S P .profile profileWs := by
  intro α c hk s _ hs
  obtain ⟨⟨off, user⟩, _⟩ := excCtx_iff.1 (hP s hs)
  cases c with
  | profile op =>
    obtain ⟨t, run, -, -, -, -, rest⟩ := Facts.profileOff s op off user
    have rd := Facts.call_profile_readinessDebug_of_off off op run
    have he : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR :=
      congrArg Prod.fst rd
    refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
    · rw [run] at h; cases h
      intro l hl _ hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [cycleAmbient_cons] at rest
      change Footprint.restore profileWs s.regs ((Loc.bBitVec_32 ._EDSCR).copy s.regs t.regs) = _
        at rest
      rw [edscr_copy_eq he] at rest
      exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore rest hl
        _ List.mem_cons_self
    · rw [run] at h; cases h
  | exc e => cases e <;> cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

end CertiFFI.Card.Rules.Release.Export.ProfileCallOk
