/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleList
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExecution
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCut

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

open IsaWitness.Std (State)
open IsaWitness.Std.MemModel.Bridge
open OSWitness.Standard.V1LaunchK

open CertiFFI.Programs.Signer.Function.Deploy

private theorem noWrites {c : CycleObs} {p : Prop}
    (recAt : CertiFFI.Card.FetchOnly.Recorded Rat p c) (mem : c.post.mem = c.start.mem) :
    replayWrites c.trace.log c.trace.mem = c.post.mem := by
  have unchanged (events : List Sail.ConcurrencyInterfaceV1.Event)
      (fetch : ∀ e ∈ events, CertiFFI.Card.Rules.Std.MemModel.Bridge.FetchOnly e) :
      replayWrites events c.trace.mem = c.trace.mem := by
    induction events with
    | nil => rfl
    | cons e es ih =>
      have head := fetch e (by simp)
      have eq : applyEvent c.trace.mem e = c.trace.mem := by
        cases e <;> first | rfl | exact False.elim head
      unfold replayWrites
      rw [List.foldl_cons,eq]
      exact ih (fun d hd => fetch d (List.mem_cons_of_mem _ hd))
  exact (unchanged _ (fun e h => (recAt.2.2.2 e h).2)).trans mem.symm

/-- A singleton exercise with a genuine miss. Every view and projection
below comes from the same ordered states and fetch-only observations.
The hit arm is vacuous. The pin is active. -/
theorem singleton {r : LaunchRecord} {F : ArmFull.Feature → Bool}
    {s : State} {ys : List State} {cs : List CycleObs} {k : LinuxK}
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (bits : Nat)
    (miss : Miss r s ys cs)
    (mem : ∀ c ∈ cs, c.post.mem = c.start.mem)
    (recAt : ∀ c ∈ cs, CertiFFI.Card.FetchOnly.Recorded Rat
      (SingleThread r.main (runN r.main s ys ([],[]))) c)
    (el : ∀ t ∈ ys, t.regs.PSTATE.EL = 0#2)
    (init : r.os.launch.init s k (r.tidOf r.main))
    (ground : LaunchGround r.os (signerD r [] (fun _ => []) F (· = runN r.main s ys ([],[])))
      r.tidOf r.main (runN r.main s ys ([],[])) k)
    (output : r.os.Output k = ([],[])) (image : ImageAtLaunch r k s) :
    let x := runN r.main s ys ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    let P := insertN ⟨fun _ _ => none⟩ x cs
    let I := signerImage r img
    let pc := r.base + BitVec.ofNat 64 SignerImage.entryOff
    let steps := cs.map (fun c => RunStep.mk r.main false .cycle c.start c.post)
    let ks := List.replicate (cs.length + 1) k
    D.Executes x ∧ TrustLink r.os Rat D r.tidOf P r.main ∧
    SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k steps ks ∧
    threadStates steps r.main = ys ∧ cycleIdx steps steps.length = cs.length ∧
    sealPos P (I.sealRet r.base) x = none ∧
    (∃ vs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
      r.os Rat D r.tidOf r.main x k ys vs ∧
      LaunchPin r.vvar r.vdso r.fa r.main pc (ImageAtLaunch r) x k ys vs) ∧
    RunTrustL Rat D r.tidOf r.main I r.base C P (SealedK T3.sealLauncher (r.tidOf r.main))
      (T3.layout r bits) pc (ImageAtLaunch r) := by
  intro x D P I pc steps ks
  have postEL (c) (hc : c ∈ cs) := el c.post (miss.2.1 ▸ List.mem_map_of_mem hc)
  obtain ⟨lk,run,states,count,raw⟩ := cycleList ⟨fun _ _ => none⟩ miss
    (fun c h => noWrites (recAt c h) (mem c h)) postEL init ground output
  have link : TrustLink r.os Rat D r.tidOf P r.main := by
    intro y hy
    change y = x at hy
    subst y
    exact raw
  have each : ∀ y, D.Executes y → ∀ i c, P.obs y i = some c →
      CertiFFI.Card.FetchOnly.Recorded Rat (SingleThread r.main x) c := by
    intro y hy i c hc
    change y = x at hy
    subst y
    rw [show P.obs x i = cs[i]? from insertN_obs _ _] at hc
    exact recAt c (List.mem_of_getElem? hc)
  obtain ⟨⟨isa,range⟩,c2⟩ := CertiFFI.Card.FetchOnly.lift C each
  have map : (threadStates steps r.main).map userSide = (x.states r.main).map userSide := by
    rw [states,show x.states r.main = ys from ite_eq_left rfl]
  have last : ks.getLast? = some k := by
    rw [List.getLast?_eq_getElem?]
    simp [ks]
  obtain ⟨vs,view,_⟩ := History.wholeView lk run
    (fun _ _ h => recordedSail c2 isa range (x := x) rfl h) map last output
  rw [states] at view
  have pin : LaunchPin r.vvar r.vdso r.fa r.main pc (ImageAtLaunch r) x k ys vs := by
    intro t ht _
    cases Option.some.inj ((runN_initial _).symm.trans ht)
    exact image
  have absent : sealPos P (I.sealRet r.base) x = none := miss.none _ _
  refine ⟨rfl,link,run,states,count,absent,⟨vs,view,pin⟩,
    ⟨c2,isa,range,?_,?_⟩,?_,?_⟩
  · intro y hy
    change y = x at hy
    subst y
    exact runN_single _
  · intro y hy _
    change y = x at hy
    subst y
    exact miss.guard
  · intro y hy n c hit
    change y = x at hy
    change sealPos P (I.sealRet r.base) y = some n at hit
    rw [hy,absent] at hit
    contradiction
  · intro y hy _
    change y = x at hy
    subst y
    exact ⟨k,ys,vs,view,pin⟩

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
