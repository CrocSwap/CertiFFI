/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleAlternatives
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleConflict

namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.OS.MemLink
open CertiFFI.Abi (imageStored)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux (LinuxK)
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel (ChipMemConfig)
open IsaWitness.Std.UserView.Abi (read64)
set_option autoImplicit false

open WitnessR T3

/-- Eliminate the positive disjunct on the conflicting-byte fixture.
Every compatible launch history fails the byte test. The execution,
guard and entry PC remain fixed throughout the argument. -/
example (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (bits : Nat) :
    let r := {seed with base := lbW Facts.entryOff}
    let x := runN r.main stR [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    let P := ExcessSample.blank
    let history := fun k0 seq ks kf =>
      LaunchK r.os r.tidOf r.main x k0 ∧ LaunchGround r.os D r.tidOf r.main x k0 ∧
      SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k0 seq ks ∧
      (threadStates seq r.main).map userSide = (x.states r.main).map userSide ∧
      ks.getLast? = some kf ∧ r.os.Output kf = x.output
    D.Executes x ∧ (∃ k0 seq ks kf, history k0 seq ks kf) ∧
      ∀ k0 seq ks kf, history k0 seq ks kf →
        ¬ (∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.2.1 →
          let va := r.base + BitVec.ofNat 64 (seg.1 + j)
          let mem := (userSide {stR with mem := x.init}).mem va
          ∃ b, imageStored hexByteAt r.base SignerImage.segments va = some b ∧
            (mem = some b ∨ (mem = none ∧ k0.stored va = some b))) := by
  intro r x D P history
  obtain ⟨hx,link,miss,_,both⟩ := pinControl seed F img C
  obtain ⟨component,bad⟩ := both (SealedK T3.sealLauncher (r.tidOf r.main)) (layout r bits)
  have split := alternatives r [] (fun _ => []) F (· = x) img C P bits
    component.single component.c2 component.isa component.range link
  obtain ⟨y,hy,existsHist,fail⟩ := split.resolve_left bad
  change y = x at hy
  subst y
  refine ⟨hx,existsHist,?_⟩
  intro k0 seq ks kf hist bytes
  apply fail k0 seq ks kf hist
  refine ⟨stR,ite_eq_left rfl,(conflictingEntry r rfl).1,bytes,?_,?_⟩
  · intro _
    obtain ⟨init,posts⟩ := (guard_iff x hist.2.2.2.1).mp (component.guard x hx miss)
    exact ⟨init stR (ite_eq_left rfl),posts⟩
  · intro n c hit
    rw [miss] at hit
    cases hit

end CertiFFI.Programs.Signer.Runtime.SealCycle
