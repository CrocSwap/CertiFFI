/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Model
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitClose

open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
open CertiFFI.Card.Rules.Std.UserView.Abi
variable {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {k kf : LinuxK} {s sf : State}
  {seq : List _root_.OSWitness.Machine.RunStep} {ks v : List LinuxK} {os : List (Option CycleObs)}

theorem prev (r : LaunchRecord) (s : State) (seq : List _root_.OSWitness.Machine.RunStep) (kf : LinuxK) (i : Nat) :
    prevState (runOf r.vvar r.vdso r.fa r.main s seq kf) r.main (threadStates seq r.main) i =
    sufPrev r.main s seq i := by
  cases i with
  | zero => simp [prevState,runOf,sufPrev]
  | succ => rfl

theorem window {img : Image}
    (first : ks[0]? = some k)
    (view : IndexedView r.os real D (r.tidOf r.main) r.main s k seq ks v kf sf)
    (body : TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (SignerFootprint r)
      (addr r Facts.lessThanBitOff) r.base img Facts.sealOff s seq ks) :
    TrustVBody r.vvar r.vdso r.fa real D r.tidOf r.main (SignerFootprint r)
      (addr r Facts.lessThanBitOff) r.base img Facts.sealOff
      (runOf r.vvar r.vdso r.fa r.main s seq kf) (threadStates seq r.main) v := by
  intro i e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret atE el entry mark
  rw [prev r] at atE
  obtain ⟨quiet,current,advance⟩ := body i e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret atE el entry mark
  have win (j : Nat) (w : InWindow (runOf r.vvar r.vdso r.fa r.main s seq kf)
      r.main (threadStates seq r.main) i ret j) : InWindowS r.main s seq i ret j :=
    ⟨w.1, fun n t lo hi h => w.2 n t lo hi ((prev r s seq kf n).trans h)⟩
  refine ⟨?_,?_,?_⟩
  · intro l hl
    apply quiet
    cases i with
    | zero => exact .inl ⟨rfl,first.trans (view.first.symm.trans hl)⟩
    | succ j =>
      obtain ⟨n,st,hn,hm,he,_,idx,hk⟩ := view.positions j e atE
      exact .inr ⟨n,st,hn,hm,he,congrArg Nat.succ idx,hk.symm.trans hl⟩
  · intro j t w h
    rw [prev r] at h
    exact current j t (win j w) h
  · intro j t u l m lo w ht hu hl hm
    rw [prev r] at ht
    have t0 : (s :: threadStates seq r.main)[j]? = some t := by cases j <;> exact ht
    obtain ⟨kp,p,chain,seg,step⟩ := view.own j t u l m t0 hu hl hm
    refine ⟨kp,p,chain,advance j l t kp p lo (win _ w) ?_,step⟩
    obtain ⟨a,n,st,start,env,bd,hk,hn,he,idx,hl,hp⟩ := seg
    rcases start with rfl | ⟨q,z,rfl,hz,hne⟩
    · exact .inl ⟨idx.symm.trans (ownIdx_of_envSeg _ _ _ env),hk,
        (Option.some.inj bd).symm,n,st,env,hn,he,hl,hp.symm⟩
    · simp only [cutBoundary,hz,Option.map_some,Option.some.injEq] at bd
      exact .inr ⟨q,n,z,st,env,hz,hne,hn,he,idx,hk,bd.symm,hl,hp.symm⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
