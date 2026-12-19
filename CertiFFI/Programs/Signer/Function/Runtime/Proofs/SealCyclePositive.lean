/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleSingle
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleEmpty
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

open CertiFFI.Abi (imageStored)

/-- The positive pin control uses all three modeled T3N launch cycles.
The marker is absent, so no seal, allocation or body is asserted for a
hit. The executable image predicate retains its optional-byte semantics.
This singleton is a test, not a supplier for the physical deployment. -/
theorem threePinned (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (bits : Nat) :
    let r := {seed with base := entry - BitVec.ofNat 64 Facts.entryOff,
                        fa := CertiFFI.Deploy.Seccomp.seccompFa}
    let k := k0 (imageStored hexByteAt r.base SignerImage.segments) (r.tidOf r.main)
    let pc := r.base + BitVec.ofNat 64 SignerImage.entryOff
    let I := signerImage r img
    ∃ (u v t : State) (cs : List CycleObs),
      let ys := [u,v,t]
      let x := runN r.main launch ys ([],[])
      let D := signerD r [] (fun _ => []) F (· = x)
      let P := insertN ⟨fun _ _ => none⟩ x cs
      let steps := cs.map (fun c => RunStep.mk r.main false .cycle c.start c.post)
      Step Rat launch u ∧ Step Rat u v ∧ Step Rat v t ∧
      D.Executes x ∧ TrustLink r.os Rat D r.tidOf P r.main ∧
      SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k steps [k,k,k,k] ∧
      threadStates steps r.main = ys ∧ cycleIdx steps steps.length = 3 ∧
      (∃ c, P.obs x 0 = some c ∧ c.start = launch) ∧
      (∀ i, (P.obs x i).isSome = true ↔ i < 3) ∧
      (∀ c ∈ cs, c.trace.singleThreaded ∧
        ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
          (.AK_ifetch ()) false ∈ c.trace.log) ∧
      sealPos P (I.sealRet r.base) x = none ∧
      prevState x r.main (x.states r.main) 3 = some t ∧
      ¬ Sealed r.base I.sealOff (userSide t) ∧
      (CertiFFI.Card.OS.Standard.Call.callProj r.os (.running k launch)).pc = pc ∧
      ImageAtLaunch r k launch ∧
      (∃ vs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        r.os Rat D r.tidOf r.main x k ys vs ∧
        LaunchPin r.vvar r.vdso r.fa r.main pc (ImageAtLaunch r) x k ys vs) ∧
      RunTrustL Rat D r.tidOf r.main I r.base C P (SealedK T3.sealLauncher (r.tidOf r.main))
        (T3.layout r bits) pc (ImageAtLaunch r) := by
  intro r k pc I
  obtain ⟨u,v,t,h,j,l⟩ := launchSteps Rat
  have image : ImageAtLaunch r k launch := image_launch rfl rfl
  have atPC : launch.regs._PC = r.base + BitVec.ofNat 64 Facts.entryOff :=
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc launch el0_launch).symm.trans image.2.2
  obtain ⟨cs,miss,mem,recAt,fetch⟩ := recordThree r ([],[]) atPC replay_launch bare_launch
    el0_launch h j l
  refine ⟨u,v,t,cs,?_⟩
  intro ys x D P steps
  have el : ∀ z ∈ ys, z.regs.PSTATE.EL = 0#2 := by
    simp only [ys,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨h.guards.1,j.guards.1,l.guards.1⟩
  have init : r.os.launch.init launch k (r.tidOf r.main) := init_k0 _ _ _ _ _
  obtain ⟨hx,link,run,states,count,absent,view,trust⟩ := singleton img C bits miss mem recAt
    el init (groundEmpty r F x launch _) rfl image
  have len : cs.length = 3 := by
    rw [← List.length_map (f := CycleObs.post),miss.2.1]
    rfl
  have endAt : prevState x r.main (x.states r.main) 3 = some t := by
    rw [show x.states r.main = ys from ite_eq_left rfl]
    rfl
  rw [len] at count run
  refine ⟨h,j,l,hx,link,run,states,count,?_,?_,?_,absent,endAt,
    trust.guard x hx absent 3 t endAt,image.2.2,image,view,trust⟩
  · rw [show P.obs x 0 = cs[0]? from insertN_obs _ _]
    exact miss.1
  · intro i
    rw [show P.obs x i = cs[i]? from insertN_obs _ _]
    simp [len]
  · intro c hc
    exact ⟨(recAt c hc).1.mpr (runN_single _),fetch c hc⟩

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
