/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Consumers
public import OSWitness.Standard.V1SealStep

public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
variable {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {k kf : LinuxK} {s sf : State}
  {seq : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK} {os : List (Option CycleObs)}

private theorem localStep {st : _root_.OSWitness.Machine.RunStep} {o : Option CycleObs}
    (h : SealStep.SealStep r.vvar r.vdso r.fa real D r.tidOf r.main k st o kf) :
    st.n = r.main ∧ StepOK r.os real D (r.tidOf r.main) k kf st := by
  rcases h with ⟨c,_,⟨n,_,env,_,cyc,el,el'⟩,eq⟩ | ⟨_,n,act,_⟩
  · exact ⟨n,.inr ⟨env,.inl ⟨cyc,el,el',eq⟩⟩⟩
  refine ⟨n,?_⟩
  rw [← n]
  rcases act with ⟨he,_,_,_,_,_,t,entry,event,_⟩ |
    ⟨he,_,_,_,_,hel,a,b,hs,hw,hr,_⟩ |
    (⟨he,_,_,_,_,eff,_,_,regs,save,_⟩ | ⟨he,record,arrives,_⟩) |
    ⟨he,_,_,_,_,hel,_,⟨a,hs⟩,eq,post,_⟩
  · rcases event with hr | ⟨hb,hp⟩
    · exact .inr ⟨he,.inr (.inl ⟨t,entry,hr⟩)⟩
    · exact .inr ⟨he,.inr (.inr (.inl ⟨t,entry,hb,hp⟩))⟩
  · exact .inr ⟨he,.inr (.inr (.inr ⟨hel,a,hs,.inl ⟨b,hw,hr⟩⟩))⟩
  · exact .inl ⟨he,.inl ⟨eff,regs,save⟩⟩
  · exact .inl ⟨he,.inr ⟨record,arrives⟩⟩
  · exact .inr ⟨he,.inr (.inr (.inr ⟨hel,a,hs,.inr ⟨post,eq⟩⟩))⟩

/-- Direct model interpretation, including the empty path and trailing
environment steps. No receipt, execution or adequacy assumption. -/
theorem modelView (path : Path r.vvar r.vdso r.fa real D r.tidOf r.main k s seq ks os kf sf) :
    ks.length = seq.length + 1 ∧ ks[0]? = some k ∧
    ks[seq.length]? = some kf ∧ cutBoundary s seq seq.length = some sf ∧
    Boundaries r.os real D (r.tidOf r.main) r.main s seq ks := by
  induction path with
  | nil =>
    exact ⟨rfl,rfl,rfl,rfl,fun _ _ h => by simp at h,
      fun _ _ _ _ h => by simp at h,fun _ _ _ h => by simp at h,fun _ h => by cases h⟩
  | @cons k l kf s sf st o rest ks os pre step tail ih =>
    obtain ⟨len,first,fin,last,b⟩ := ih
    obtain ⟨n,ok⟩ := localStep (r := r) step
    refine ⟨by simp [len],rfl,fin,?_,?_,?_,?_,?_⟩
    · cases rest <;> exact last
    · rintro (_|i) a ha
      · cases Option.some.inj ha; exact n
      · exact b.mainOnly i a ha
    · rintro (_|i) a u v ha hu hv
      · cases Option.some.inj ha
        cases Option.some.inj hu
        cases Option.some.inj (first.symm.trans hv)
        exact ok
      · exact b.step i a u v ha hu hv
    · rintro (_|i) a d ha hd
      · cases Option.some.inj ha; exact b.initial d hd
      · exact b.adjacent i a d ha hd
    · intro a ha
      cases Option.some.inj ha
      rw [pre]
      exact ⟨rfl,rfl⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
