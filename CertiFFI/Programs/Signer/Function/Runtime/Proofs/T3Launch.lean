/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Page
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Three
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3View
open OSWitness.Deploy.MemLink (sealPos)
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.OS.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.T3N

private theorem own {a : Setup} {k : LinuxK} {s t : State} {E : RealRun → Prop}
    (el : s.regs.PSTATE.EL = 0#2) (h : Step Rat s t) :
    OwnStep a.r.os Rat (a.deploy E) (a.r.tidOf a.r.main) k s k t :=
  ⟨k,s,.done ⟨rfl,rfl⟩,.inl ⟨step_run h,el,h.guards.1,rfl⟩⟩

/-- The three-cycle arm only. The guard applies to all four actual indices
including the state after the last cycle. The trace condition is for this
singleton deployment and does not constrain other executions. -/
theorem never_launch (a : Setup) (k : LinuxK)
    (fa : a.r.fa = OSWitness.Linux.Seccomp.seccompFa)
    (cfg : LaunchCfgK (V1.v1LaunchCfg a.path a.fp) k (a.r.tidOf a.r.main))
    (base : a.r.base = entry - BitVec.ofNat 64 Facts.entryOff)
    (stored : k.stored = CertiFFI.Abi.imageStored hexByteAt a.r.base SignerImage.segments)
    (init : a.r.os.launch.init launch k (a.r.tidOf a.r.main))
    (finish : ∀ u v t, Step Rat launch u → Step Rat u v → Step Rat v t →
      ∃ kf p out, let x := runN a.r.main launch [u,v,t] out
                  EnvChain a.r.os (a.deploy (· = x)) (a.r.tidOf a.r.main) k t kf p ∧
                    a.r.os.Output kf = out) :
    ∃ n : Never, n.OK a ∧ C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
      (∀ c ∈ n.obs, c.trace.singleThreaded ∧
        ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
          (.AK_ifetch ()) false ∈ c.trace.log) ∧ n.launch = launch ∧ n.k = k ∧
      n.obs.length = 3 ∧
      sealPos (n.proj a) (a.image.sealRet a.r.base) (n.run a) = none ∧
      ∀ i < 4, ∃ p, prevState (n.run a) a.r.main ((n.run a).states a.r.main) i = some p ∧
        ¬ Sealed a.r.base Facts.sealOff (userSide p) := by
  have img := image_launch (k := k) (r := a.r) base stored
  obtain ⟨u,v,t,h,j,l⟩ := launchSteps Rat
  obtain ⟨kf,p,out,env,ho⟩ := finish u v t h j l
  have view := view_three a k k k k kf launch u v t p out
    ⟨launch,by simp [runN],init⟩
    ⟨own (a := a) el0_launch h, own (a := a) h.guards.1 j,
     own (a := a) j.guards.1 l, env⟩ ho
  obtain ⟨obs,ok,c2,st⟩ := never_three a k _ out fa cfg img replay_launch bare_launch
    el0_launch h j l view
  let n : Never := ⟨launch,[u,v,t],out,obs,k,[k,k,k,k]⟩
  have miss : Miss a.r n.launch n.post n.obs := ok.2.2.1
  refine ⟨n,ok,c2,st,rfl,rfl,?_,miss.none _ _,?_⟩
  · have posts := miss.2.1
    rw [← List.length_map (f := CycleObs.post), posts]
    rfl
  · intro i hi
    have prev : ∃ p, prevState (n.run a) a.r.main ((n.run a).states a.r.main) i = some p := by
      cases i with
      | zero => exact ⟨_,runN_initial _⟩
      | succ i =>
        have lt : i < [u,v,t].length := by simp; omega
        exact ⟨[u,v,t][i], by simp [Never.run,runN,n,prevState]⟩
    obtain ⟨p,hp⟩ := prev
    exact ⟨p,hp,miss.guard i p hp⟩

end CertiFFI.Programs.Signer.Runtime.T3
