/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed
import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCyclePositive

/- Type checks for the two existing signer results and the guarded
consequence. The argument is the still-open proof target. -/
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel
open IsaWitness.Std (State)
set_option autoImplicit false

example (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (P : CycleProj)
    (bits : Nat)
    (h : RunTrustL Rat (signerD r path fp F₀ E) r.tidOf r.main (signerImage r img)
      r.base C P (SealedK ⟨[SealFacts.filterWords]⟩ (r.tidOf r.main)) (T3.layout r bits)
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)) :
    (type_of% (card_v1C_launched_closed r path fp F₀ E img h.trustVL)) ∧
    (type_of% (card_v1C'_signer r path fp F₀ E img h.toRunTrust.trustV)) ∧
    TrustVLNC r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main
      (SignerFootprint r) (r.base + BitVec.ofNat 64 Facts.lessThanBitOff) r.base img Facts.sealOff
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r) :=
  ⟨card_generic_launched (signerImage r img) r.base C P
     (signerFootprint_lowHalf r) h,
   card_generic (signerImage r img) r.base C P
     (signerFootprint_lowHalf r) h.toRunTrust,
   h.trustVLNC⟩

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open OSWitness.Standard (prevState)
open CertiFFI.Card.OS.MemLink

/-- Apply the launched card to the actual three-step model, with the
signer function image. Discharge the entry implication on the view
returned by the card. Its body and view also witness the component
on this singleton. There is no sealed function call in this test. -/
example (seed : LaunchRecord) (F : ArmFull.Feature → Bool) (C : ChipMemConfig) (bits : Nat) :
    let r := {seed with base := entry - BitVec.ofNat 64 Facts.entryOff,
                        fa := CertiFFI.Deploy.Seccomp.seccompFa}
    let pc := r.base + BitVec.ofNat 64 SignerImage.entryOff
    ∃ u v t P,
      let x := T3.runN r.main launch [u,v,t] ([],[])
      let D := signerD r [] (fun _ => []) F (· = x)
      Step Rat launch u ∧ Step Rat u v ∧ Step Rat v t ∧
      D.Executes x ∧ sealPos P ((signerImage r ltbImg).sealRet r.base) x = none ∧
      ∃ h : RunTrustL Rat D r.tidOf r.main (signerImage r ltbImg) r.base C P
          (SealedK T3.sealLauncher (r.tidOf r.main)) (T3.layout r bits) pc (ImageAtLaunch r),
        (type_of% (card_v1C'_signer r [] (fun _ => []) F (· = x) ltbImg h.toRunTrust.trustV)) ∧
        ∃ k ys ks, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
          r.os Rat D r.tidOf r.main x k ys ks ∧
          prevState x r.main ys 0 = some launch ∧
          (CertiFFI.Card.OS.Standard.Call.callProj r.os (.running k launch)).pc = pc ∧
          ImageAtLaunch r k launch := by
  intro r pc
  obtain ⟨u,v,t,cs,a,b,c,hx,_,_,_,_,_,_,_,miss,_,_,_,img,_,good⟩ :=
    SealCycle.threePinned seed F ltbImg C bits
  let x := T3.runN r.main launch [u,v,t] ([],[])
  let P := T3.insertN ⟨fun _ _ => none⟩ x cs
  have launched : type_of% (card_v1C_launched_closed r [] (fun _ => []) F (· = x)
      ltbImg good.trustVL) :=
    card_generic_launched (signerImage r ltbImg) r.base C P (signerFootprint_lowHalf r) good
  obtain ⟨k,ys,ks,view,pin,body⟩ := launched x hx
  have initial : prevState x r.main ys 0 = some launch := T3.runN_initial (ys := [u,v,t]) _
  have atPC : (CertiFFI.Card.OS.Standard.Call.callProj r.os (.running k launch)).pc = pc :=
    img.2.2
  refine ⟨u,v,t,P,a,b,c,hx,miss,good,?_,k,ys,ks,view,initial,atPC,pin launch initial atPC⟩
  intro y hy
  change y = x at hy
  subst y
  exact ⟨k,ys,ks,view,body⟩

end CertiFFI.Programs.Signer.Runtime
