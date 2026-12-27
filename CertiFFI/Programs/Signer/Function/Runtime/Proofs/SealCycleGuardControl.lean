/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleBlank
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Card.T3N
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Card.OS.MemLink T3
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux (LinuxK)
open IsaWitness.Std.MemModel (ChipMemConfig)
set_option autoImplicit false
noncomputable section

open WitnessR

/-- A separate obstruction on an exact empty projection. Linux launch
registers are compatible with a synthetic frame at VA zero. The wrapped
witness base places the saved LR at the chosen marker. This fixture
does not assert a signer ELF launch, a valid load base or any execution
outside the singleton specified here. -/
theorem guardControl (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : IsaWitness.Std.UserView.Abi.Image) (C : ChipMemConfig) :
    let r := {seed with base := lbW Facts.lessThanBitOff}
    let x := runN r.main stR [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    let I := signerImage r img
    let P := ExcessSample.blank
    D.Executes x ∧ ExecSingleThread r.os D r.main ∧ C2At r.os D C P ∧
    HwISAC r.os Rat D P ∧ CovRange r.os D P ∧ TrustLink r.os Rat D r.tidOf P r.main ∧
    (∀ y i, P.obs y i = none) ∧ sealPos P (I.sealRet r.base) x = none ∧
    (∃ k ys ks, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
      r.os Rat D r.tidOf r.main x k ys ks) ∧
    prevState x r.main (x.states r.main) 0 = some stR ∧
    Sealed r.base I.sealOff (userSide stR) ∧ ¬ RunConditions Rat D r.main I r.base C P ∧
    let clean := runN r.main launch [] ([],[])
    let other := signerD r [] (fun _ => []) F (· = clean)
    other.Executes clean ∧ ∀ K A, RunTrust Rat other r.tidOf r.main I r.base C P K A := by
  intro r x D I P
  obtain ⟨hx,single,link⟩ := emptyLinkAt r F P stR
    ⟨launchRegs_stR,V1LaunchK.launchKFor_launchK _ _,resumeBase_stR,
      btype_stR,dit_stR,Or.inr ssbs_stR,rfl⟩
  have miss : sealPos P (I.sealRet r.base) x = none := by
    apply sealPos_eq_none_iff.mpr
    intro i c h
    cases h
  obtain ⟨⟨isa,range⟩,c2⟩ := CertiFFI.Card.FetchOnly.lift (real := Rat) (O := r.os)
    (single := True) (D := D) (P := P) C (fun _ _ _ _ h => by cases h)
  have marker : Sealed r.base I.sealOff (userSide stR) :=
    sealed_stR (cardOff := Facts.lessThanBitOff) (sealOff := Facts.sealOff) (by decide)
  have first : prevState x r.main (x.states r.main) 0 = some stR := by
    rw [show x.states r.main = [] from ite_eq_left rfl]
    exact runN_initial _
  exact ⟨hx,single,c2,isa,range,link,fun _ _ => rfl,miss,
    preNone single c2 isa range link _ x hx miss,first,marker,
    fun cond => cond.guard x hx miss 0 stR first marker,
    rfl,(emptyComponent r F img C).2.2⟩

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
