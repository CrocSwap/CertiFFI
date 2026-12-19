/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NEvents
public import CertiFFI.Card.FetchOnly.Record
public import CertiFFI.Programs.Signer.Function.Card.T3N.Steps
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Miss
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Setup
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.FetchOnly
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open CertiFFI.Programs.Signer.Function.Card.T3N
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open IsaWitness.Std.MemModel.Bridge

variable {s t : State}

private theorem off (base : BitVec 64) :
    let e := base + BitVec.ofNat 64 Facts.entryOff
    let root := base + BitVec.ofNat 64 Facts.postSealRootOff
    e ≠ root ∧ e + 4 ≠ root ∧ e + 4 + 4 ≠ root := by
  dsimp only
  simp only [BitVec.add_assoc]
  refine ⟨?_,?_,?_⟩ <;> intro h <;>
    have hh := congrArg (· - base) h <;>
    simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at hh <;>
    exact (by decide : _ ≠ _) hh

private theorem stepFacts (h : Step Rat s t) (rs : Replay s) :
    SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ Bare t ∧ Replay t := by
  obtain ⟨a,b,d⟩ := h.carry.banks
  exact ⟨step_run h, h.guards.1, h.guards.2, rs.of_regs a b d⟩

private theorem project {n : Never} {a : Setup}
    (hs : ∀ c ∈ n.obs, Recorded Rat (SingleThread a.r.main (n.run a)) c) :
    TraceOK a (n.run a) (n.proj a) ∧
    C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
    ∀ c ∈ n.obs, c.trace.singleThreaded := by
  have h : ∀ x, (a.deploy (· = n.run a)).Executes x → ∀ i c,
      (n.proj a).obs x i = some c → Recorded Rat (SingleThread a.r.main (n.run a)) c := by
    intro x hx i c hc
    change x = n.run a at hx
    subst x
    rw [Never.proj, insertN_obs] at hc
    exact hs c (List.mem_of_getElem? hc)
  have q := CertiFFI.Card.FetchOnly.lift a.chip h
  refine ⟨q.1,q.2,?_⟩
  intro c hc
  rw [(hs c hc).1]
  exact runN_single _

/-- Produce the three ordered observations before selecting a view.
Each uses the single-thread predicate of this exact execution. -/
theorem recordThree (r : LaunchRecord) (out : List (BitVec 8) × List (BitVec 8))
    {u v : State} (pc : s.regs._PC = r.base + BitVec.ofNat 64 Facts.entryOff)
    (rs : Replay s) (bs : Bare s) (el : s.regs.PSTATE.EL = 0#2)
    (h : Step Rat s u) (j : Step Rat u v) (l : Step Rat v t) :
    ∃ cs : List CycleObs, Miss r s [u,v,t] cs ∧
      (∀ c ∈ cs, c.post.mem = c.start.mem) ∧
      (∀ c ∈ cs, Recorded Rat (SingleThread r.main (runN r.main s [u,v,t] out)) c) ∧
      ∀ c ∈ cs, ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4
        (some va) (.AK_ifetch ()) false ∈ c.trace.log := by
  let single := SingleThread r.main (runN r.main s [u,v,t] out)
  obtain ⟨hu,eu,bu,ru⟩ := stepFacts h rs
  obtain ⟨hv,ev,bv,rv⟩ := stepFacts j ru
  obtain ⟨ht,_,bt,rt⟩ := stepFacts l rv
  obtain ⟨c0,s0,p0,log0,f0⟩ := record hu single h.events
  obtain ⟨c1,s1,p1,log1,f1⟩ := record hv single j.events
  obtain ⟨c2,s2,p2,log2,f2⟩ := record ht single l.events
  refine ⟨[c0,c1,c2],?_,?_,?_,?_⟩
  · obtain ⟨ne0,ne1,ne2⟩ := off r.base
    exact Miss.cons s0 p0 el hu (by rw [pc]; exact ne0) rs bs
      (Miss.cons s1 p1 eu hv (by rw [h.carry.pc,pc]; exact ne1) ru bu
        (Miss.one s2 p2 ev ht (by rw [j.carry.pc,h.carry.pc,pc]; exact ne2) rv rt bv bt))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [s0,s1,s2,p0,p1,p2]
    exact ⟨h.carry.mem,j.carry.mem,l.carry.mem⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨f0,f1,f2⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [log0,log1,log2]
    exact ⟨h.payload,j.payload,l.payload⟩

/-- The trace label must be the actual run's SingleThread predicate.
The final conjunct discharges that predicate for every recorded cycle. -/
theorem never_three (a : Setup) (k : LinuxK) (ks : List LinuxK)
    (out : List (BitVec 8) × List (BitVec 8)) {u v : State}
    (fa : a.r.fa = CertiFFI.Deploy.Seccomp.seccompFa)
    (cfg : LaunchCfgK (V1.v1LaunchCfg a.path a.fp) k (a.r.tidOf a.r.main))
    (img : ImageAtLaunch a.r k s) (rs : Replay s) (bs : Bare s)
    (el : s.regs.PSTATE.EL = 0#2)
    (h : Step Rat s u) (j : Step Rat u v) (l : Step Rat v t)
    (view : let x := runN a.r.main s [u,v,t] out
            CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data a.r.os Rat (a.deploy (· = x)) a.r.tidOf a.r.main x k [u,v,t] ks) :
    ∃ obs : List CycleObs, let n : Never := ⟨s,[u,v,t],out,obs,k,ks⟩
      n.OK a ∧
      C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
      ∀ c ∈ n.obs, c.trace.singleThreaded ∧
        ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
          (.AK_ifetch ()) false ∈ c.trace.log := by
  have pc : s.regs._PC = a.r.base + BitVec.ofNat 64 Facts.entryOff :=
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s el).symm.trans img.2.2
  obtain ⟨cs,miss,_,seen,allFetch⟩ := recordThree a.r out pc rs bs el h j l
  let n : Never := ⟨s,[u,v,t],out,cs,k,ks⟩
  obtain ⟨tr,con,st⟩ := project (n := n) (a := a) seen
  exact ⟨cs,⟨fa,tr,miss,⟨runN_initial _,cfg,img,rs⟩,view⟩,con,
    fun c hc => ⟨st c hc,allFetch c hc⟩⟩

theorem replay_launch : Replay launch :=
  ⟨tcr_launch.1,tcr_launch.2.1,tcr2_launch,pac_launch⟩

theorem bare_launch : Bare launch :=
  ⟨x29_launch, read0_launch, read8_launch⟩

end CertiFFI.Programs.Signer.Runtime.T3
