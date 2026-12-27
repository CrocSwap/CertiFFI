/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleEmpty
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

/-- A countermodel to sufficiency of the six inputs, **not** a physical
run. Use the second T3N launch cycle as an excess observation at zero.
The synthetic load base places the seal marker at that cycle's PC.
No prefix of the empty execution ends at that PC. -/
theorem excessControl (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : IsaWitness.Std.UserView.Abi.Image) (C : ChipMemConfig) :
    ∃ (base : VA) (P : CycleProj),
      let r := {seed with base := base}
      let x := runN r.main launch [] ([],[])
      let D := signerD r [] (fun _ => []) F (· = x)
      let I := signerImage r img
      D.Executes x ∧ ExecSingleThread r.os D r.main ∧ C2At r.os D C P ∧
      HwISAC r.os Rat D P ∧ CovRange r.os D P ∧ TrustLink r.os Rat D r.tidOf P r.main ∧
      (∃ k ys ks, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        r.os Rat D r.tidOf r.main x k ys ks) ∧
      RunConditions Rat D r.main I base C P ∧
      (∃ d, P.obs x 0 = some d ∧ d.pc = I.sealRet base) ∧
      sealPos P (I.sealRet base) x = some 0 ∧
      ∀ SealK AL, ¬ RunTrust Rat D r.tidOf r.main I base C P SealK AL := by
  obtain ⟨u,v,t,a,b,_⟩ := launchSteps Rat
  obtain ⟨c,start,_,_,recAt⟩ := CertiFFI.Card.FetchOnly.record (step_run b) True b.events
  let base := c.pc - BitVec.ofNat 64 Facts.postSealRootOff
  let P : CycleProj := ⟨fun _ i => [c][i]?⟩
  refine ⟨base,P,?_⟩
  intro r x D I
  obtain ⟨hx,single,link⟩ := emptyLink r F P
  have recd : ∀ y, D.Executes y → ∀ i d, P.obs y i = some d →
      CertiFFI.Card.FetchOnly.Recorded Rat True d := by
    intro y _ i d h
    cases i with
    | zero => cases Option.some.inj (show some c = some d from h); exact recAt
    | succ i => cases h
  obtain ⟨⟨isa,range⟩,c2⟩ := CertiFFI.Card.FetchOnly.lift C recd
  obtain ⟨k,seq,ks,kf,vs,_,_,_,_,_,_,view,_⟩ := execution single c2 isa range link x hx
  have hit : sealPos P (I.sealRet base) x = some 0 :=
    sealPos_eq_some_iff.mpr ⟨⟨c,rfl,(BitVec.sub_add_cancel _ _).symm⟩,by intros; omega⟩
  have cond : RunConditions Rat D r.main I base C P := by
    refine ⟨c2,isa,range,single,?_⟩
    intro y hy miss
    change y = x at hy
    change sealPos P (I.sealRet base) y = none at miss
    rw [hy,hit] at miss
    contradiction
  refine ⟨hx,single,c2,isa,range,link,⟨_,_,_,view⟩,cond,(sealPos_eq_some_iff.mp hit).1,hit,?_⟩
  intro SealK AL h
  obtain ⟨_,_,_,_,hseal,_⟩ := h.link x hx 0 c hit rfl (single x hx)
  obtain ⟨_,ys,_,hpref,_,len,_⟩ := hseal.2.2.1
  have zero : (x.states r.main).length = 0 := by simp [x,runN]
  have stop := hpref.2.2.2.2.2
  rw [show ys.length = 0 by omega] at stop
  have first : prevState x r.main ys 0 = some launch :=
    runN_initial (ys := []) r.main
  have eq := congrArg (·.regs._PC) ((Option.some.inj (first.symm.trans stop)).trans start)
  have bad := congrArg (· - launch.regs._PC) (eq.trans a.carry.pc)
  rw [BitVec.sub_self,BitVec.add_comm,BitVec.add_sub_cancel] at bad
  exact (by decide : 0#64 ≠ 4#64) bad

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
