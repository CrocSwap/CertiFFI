/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Adapters
public import OSWitness.Standard.V1ToReceipts

public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false

/-- Keep all raw indices, including the gaps between consecutive CPU labels. -/
@[expose] def Exact (k : LinuxK) (s : State) (seq : List _root_.OSWitness.Machine.RunStep)
    (ks : List LinuxK) (os : List (Option CycleObs × V1ProcessFrame.Source)) (b : Receipt) : Prop :=
  b.kernel = k ∧ b.start = s ∧ b.history.seq = seq ∧ b.history.ks = ks ∧
    (∀ i, b.labels i = ((os[i]?).map Prod.fst).join) ∧
    ∀ i l, os[i]? = some l → b.history.source i = l.2

structure Bridge (g : Setup) (a : Input) (r : LaunchRecord)
    (real : Type) [SailReal real] (D : DeploymentConstraints r.os) (M : RealSys)
    (term : LinuxK → Nat → Nat → Prop) (S : Seal.Source) (rp : Receipt → Nat → Prop) : Prop where
  terminal : S.termFP = term
  atomic : S.atomicOK = stepOK r.vvar r.vdso r.fa real D r.tidOf r.main
  every : ∀ k s seq ks os kf sf, X g a r k s → RealPath M k s seq ks os kf sf →
    ∃ b, S.actual b ∧ Exact k s seq ks os b
  source : ∀ b, S.actual b →
    PathReceipt r.vvar r.vdso r.fa r.main M (X g a r) b
  inputs : StructInputs r.vvar r.vdso r.fa real D r.tidOf r.main [SignerV1Filter.v2Prog]
    (obsOf S rp) (X g a r)

variable {g : Setup} {a : Input} {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {M : RealSys} {term : LinuxK → Nat → Nat → Prop}
  {S : Seal.Source} {rp : Receipt → Nat → Prop}

theorem bridge
    (adequate : Adequate r.vvar r.vdso r.fa real D r.tidOf r.main M)
    (runs : ExecutesPaths r.vvar r.vdso r.fa D r.main M (X g a r))
    (cut : SealCut r.tidOf r.main [SignerV1Filter.v2Prog] (X g a r))
    (policy : Policy r.fa [SignerV1Filter.v2Prog]) :
    ∃ S rp, Bridge g a r real D M term S rp := by
  obtain ⟨o,t,f,all,src,inp⟩ := toReceipts _ _ _ _ _ _ _ _ _ _ _ adequate runs cut policy
  exact ⟨⟨o.actual, o.atomicOK, o.termFP⟩, o.repark, t, f, all, src, inp⟩

theorem Exact.atCycle {k s seq ks os b} (h : Exact k s seq ks os b)
    {i : Nat} {st : _root_.OSWitness.Machine.RunStep} {c : CycleObs}
    (action : seq[i]? = some st) (cycle : ((os[i]?).map Prod.fst).join = some c) :
    b.history.seq[i]? = some st ∧ b.labels i = some c := by
  rw [h.2.2.1, h.2.2.2.2.1 i, cycle]
  exact ⟨action, rfl⟩

theorem ending {k s seq ks os kf sf} (path : RealPath M k s seq ks os kf sf) :
    ks[seq.length]? = some kf ∧ cutBoundary s seq seq.length = some sf := by
  induction path with
  | nil => exact ⟨rfl, rfl⟩
  | @cons k l kf s sf st o rest ks os pre step tail ih =>
    refine ⟨ih.1, ?_⟩
    cases rest with
    | nil => exact ih.2
    | cons => exact ih.2

variable (br : Bridge g a r real D M term S rp)
include br

/-- Both endpoints, the execution and the live ending belong to the very
path whose raw steps and kernel records were supplied. -/
theorem project {k s seq ks os kf sf} (x : X g a r k s)
    (path : RealPath M k s seq ks os kf sf) :
    ∃ b, S.actual b ∧ Exact k s seq ks os b ∧ b.ending = none ∧
      b.run = runOf r.vvar r.vdso r.fa r.main s seq kf ∧
      ∃ v, IndexedView r.os real D (r.tidOf r.main) r.main s k seq ks v kf sf ∧
        EndpointF r.os real term (r.tidOf r.main) kf sf b.run none := by
  obtain ⟨b,hb,id⟩ := br.every _ _ _ _ _ _ _ x path
  obtain ⟨_,live,_,ys,l,t,back,_,_,run⟩ := br.source b hb
  obtain ⟨v,l',t',view,last,ep⟩ := (structLink br.inputs b hb).view
  have ⟨hk,hs,hseq,hks,_⟩ := id
  rw [hk,hs,hseq,hks] at back
  rw [hs,hseq] at run
  rw [hs,hk,hseq,hks] at view

  obtain ⟨pk,ps⟩ := ending path
  obtain ⟨bk,bs⟩ := ending back
  have h1 := Option.some.inj (bk.symm.trans pk)
  have h2 := Option.some.inj (view.tail.1.symm.trans pk)
  have h3 := Option.some.inj (view.tail.2.1.symm.trans ps)
  rw [h1] at run
  rw [h2,h3] at view ep
  rw [live] at ep
  refine ⟨b,hb,id,live,run,v,?_,?_⟩
  · exact view
  · rw [← br.terminal]
    exact ep

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
