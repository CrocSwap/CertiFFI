/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Bridge
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
open IsaWitness.Std.UserView.Abi IsaWitness.Std.UserView
set_option autoImplicit false
variable {g : Setup} {a : Input} {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {M : RealSys} {term : LinuxK → Nat → Nat → Prop}
  {S : Seal.Source} {rp : Receipt → Nat → Prop}

variable (br : Bridge g a r real D M term S rp)
include br

variable {k₀ : LinuxK} {s₀ : State} {seq : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK}
  {os : List (Option CycleObs × V1ProcessFrame.Source)} {kf : LinuxK} {sf : State}
  (x : X g a r k₀ s₀) (path : RealPath M k₀ s₀ seq ks os kf sf)
include x path

theorem ownPath :
    ∃ v, IndexedView r.os real D (r.tidOf r.main) r.main s₀ k₀
      seq ks v kf sf ∧
      EndpointF r.os real term (r.tidOf r.main) kf sf (runOf r.vvar r.vdso r.fa r.main s₀ seq kf) none ∧
      ∀ i s t k l, (s₀ :: threadStates seq r.main)[i]? = some s →
        (threadStates seq r.main)[i]? = some t → v[i]? = some k → v[i+1]? = some l →
        OwnStepP r.os real D (SegEnds r.main s₀ seq ks i)
          (r.tidOf r.main) k s l t := by
  obtain ⟨b,hb,exactB,live,run,_⟩ := project br x path
  obtain ⟨hk,hs,ha,hr,_⟩ := exactB
  obtain ⟨v,l,t,view,ep,rest⟩ := own structLink br.inputs hb
  rw [hs,hk,ha,hr] at view
  rw [hs,ha,hr] at rest
  obtain ⟨pk,ps⟩ := ending path
  have eqK := Option.some.inj (view.tail.1.symm.trans pk)
  have eqS := Option.some.inj (view.tail.2.1.symm.trans ps)
  rw [eqK,eqS] at view ep
  rw [live,run] at ep
  rw [← br.terminal]
  exact ⟨v,view,ep,rest⟩

theorem atEntryPath (img : Image)
    (body : TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (SignerFootprint r)
      (addr r Facts.lessThanBitOff) r.base img Facts.sealOff s₀ seq ks)
    (i : Nat) (e : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : _root_.OSWitness.Machine.VA)
    (atE : sufPrev r.main s₀ seq i = some e) (level : e.regs.PSTATE.EL = 0#2)
    (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff)
      pa pb ret r.base img (userSide e))
    (mark : Sealed r.base Facts.sealOff (userSide e)) :
    ∃ v, IndexedView r.os real D (r.tidOf r.main) r.main s₀ k₀
      seq ks v kf sf ∧
      EndpointF r.os real term (r.tidOf r.main) kf sf (runOf r.vvar r.vdso r.fa r.main s₀ seq kf) none ∧
      (∀ k, SegStart r.main seq ks i k →
        LinuxQuiet (r.tidOf r.main) (SignerFootprint r) k (userSide e) ∧ RseqCsIsolated (r.tidOf r.main) k) ∧
      (∀ j s, InWindowS r.main s₀ seq i ret j →
        sufPrev r.main s₀ seq j = some s → s.regs.PSTATE.EL = 0#2 →
        CardEntryS (addr r Facts.lessThanBitOff) pa pb s ∧ ResidentX (addr r Facts.lessThanBitOff) pa pb s) ∧
      (∀ j k s l p, i ≤ j → InWindowS r.main s₀ seq i ret (j+1) →
        SegEnds r.main s₀ seq ks j k s l p → p.regs.PSTATE.EL = 0#2 →
        CardEntryS (addr r Facts.lessThanBitOff) pa pb p ∧ ResidentX (addr r Facts.lessThanBitOff) pa pb p ∧
        ViewKept r.os (SignerFootprint r) k (userSide s) l (userSide p)) := by
  obtain ⟨b,hb,exactB,live,run,_⟩ := project br x path
  obtain ⟨hk,hs,ha,hr,_⟩ := exactB
  rw [← hs, ← ha, ← hr] at body
  rw [← hs, ← ha] at atE
  obtain ⟨v,l,t,view,ep,rest⟩ := atEntry structLink br.inputs hb img body i e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret atE level entry mark
  rw [hs,hk,ha,hr] at view
  rw [hs,ha,hr] at rest
  obtain ⟨pk,ps⟩ := ending path
  have eqK := Option.some.inj (view.tail.1.symm.trans pk)
  have eqS := Option.some.inj (view.tail.2.1.symm.trans ps)
  rw [eqK,eqS] at view ep
  rw [live,run] at ep
  rw [← br.terminal]
  exact ⟨v,view,ep,rest⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
