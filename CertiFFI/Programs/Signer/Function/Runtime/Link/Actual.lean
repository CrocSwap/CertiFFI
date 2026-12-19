/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Use
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
variable {g : Setup} {a : Input} {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {M : RealSys} {term : LinuxK → Nat → Nat → Prop}
  {S : Seal.Source} {rp : Receipt → Nat → Prop}

/-- The two separate proof obligations apply to every real cycle, even when
no path from an X state has yet been exhibited. -/
@[expose] def WalkProof (M : RealSys) : Prop :=
  ∀ k st c src k', M.step k st (some c,src) k' → Thread.CoveredTTW Thread.armCls c.trace.log

@[expose] def RangeProof (M : RealSys) : Prop :=
  ∀ k st c src k', M.step k st (some c,src) k' → ∀ e ∈ c.trace.log, Thread.InRange e

theorem memory (C : ChipMemConfig)
    (c2 : Conformance.ConformsTraceV2 C (fun tr =>
      ∃ k st c src k', M.step k st (some c,src) k' ∧ tr = toIface c.trace))
    (single : ∀ k st c src k', M.step k st (some c,src) k' → c.trace.singleThreaded)
    (walk : WalkProof M) (range : RangeProof M) :
    ∀ k st c src k', M.step k st (some c,src) k' → ReadsLatest c :=
  readsLatest_of_planned M C c2 fun k st c src l h =>
    ⟨single k st c src l h,walk k st c src l h,range k st c src l h⟩
/-- D2672 separates observed single-threadedness from the coverage proofs.
In particular the derived memory field is never an extra signed premise. -/
theorem adequateOfSteps (C : ChipMemConfig)
    (shape : AdequateShape r.main M)
    (isa : AdequateIsa real M)
    (sail : AdequateSail real M)
    (kernel : AdequateKernel r.vvar r.vdso r.fa real D r.tidOf r.main M)
    (obs : AdequateObs r.vvar r.vdso r.fa real D r.tidOf M)
    (c2 : RealC2 M C)
    (single : ∀ k st c src k', M.step k st (some c,src) k' → c.trace.singleThreaded)
    (walk : WalkProof M) (range : RangeProof M) :
    Adequate r.vvar r.vdso r.fa real D r.tidOf r.main M :=
  ⟨shape,isa,sail,memory C c2 single walk range,kernel,obs⟩


theorem asModel (A : Adequate r.vvar r.vdso r.fa real D r.tidOf r.main M)
    {k s seq ks ls kf sf} (p : RealPath M k s seq ks ls kf sf) :
    Path r.vvar r.vdso r.fa real D r.tidOf r.main k s seq ks (ls.map Prod.fst) kf sf := by
  induction p with
  | nil => exact .nil _ _
  | @cons k l kf s sf st o rest ks os pre step tail ih =>
    refine .cons pre ?_ ih
    obtain ⟨o,src⟩ := o
    cases o with
    | none => exact .inr ⟨rfl,A.kernel _ _ _ _ step⟩
    | some c =>
      obtain ⟨n,t,e,h,el,el',eq⟩ := A.shape _ _ _ _ _ step
      exact .inl ⟨c,rfl,⟨n,t,e,h,A.sail _ _ _ _ _ step,el,el'⟩,eq⟩

variable (br : Bridge g a r real D M term S rp)
include br

theorem occurrence {b : Receipt} (hb : S.actual b) {i st c}
    (hi : b.history.seq[i]? = some st) (hl : b.labels i = some c) :
    ∃ k src l, M.step k st (some c,src) l := by
  obtain ⟨_,_,_,ls,kf,sf,path,labels,_,_⟩ := br.source b hb
  obtain ⟨k,l,o,src,_,_,h,step⟩ := real_step path hi
  rw [labels i,h] at hl
  change o = some c at hl
  subst o
  exact ⟨k,src,l,step⟩

theorem coverageOfSteps (walk : WalkProof M) (range : RangeProof M) :
    TTWCoveredArm (obsOf S rp) ∧ SealCovRange S.actual := by
  have w : TTWCoveredArm (obsOf S rp) := by
    intro b hb j c hit
    obtain ⟨i,st,hi,_,_,hl⟩ := (structLink br.inputs b hb).aligned.source hit
    obtain ⟨k,src,l,h⟩ := occurrence br hb hi hl
    exact walk k st c src l h
  refine ⟨w,(coverage br.inputs w).mpr ?_⟩
  intro b hb i st c hi _ hl
  obtain ⟨k,src,l,h⟩ := occurrence br hb hi hl
  exact range k st c src l h

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
