/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleComponent
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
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

/-- A finite observation list with connected states, memory replay
and EL0 on both sides gives a concrete kernel history with one record
per cycle boundary. No environment or kernel actions are inserted. -/
theorem cycleList {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {s : State} {ys : List State} {cs : List CycleObs} {k : LinuxK}
    {out : List (BitVec 8) × List (BitVec 8)}
    (P : CycleProj) (miss : Miss r s ys cs)
    (replay : ∀ c ∈ cs, replayWrites c.trace.log c.trace.mem = c.post.mem)
    (el : ∀ c ∈ cs, c.post.regs.PSTATE.EL = 0#2)
    (init : r.os.launch.init s k (r.tidOf r.main))
    (ground : LaunchGround r.os D r.tidOf r.main (runN r.main s ys out) k)
    (output : r.os.Output k = out) :
    let x := runN r.main s ys out
    let Q := insertN P x cs
    let steps := cs.map (fun c => _root_.OSWitness.Machine.RunStep.mk r.main false .cycle c.start c.post)
    let ks := List.replicate (cs.length + 1) k
    LaunchK r.os r.tidOf r.main x k ∧
    SeqRunKWith r.os Rat D r.tidOf (Recorded Q x) r.main x k steps ks ∧
    threadStates steps r.main = ys ∧ cycleIdx steps steps.length = cs.length ∧
    SeqAArch64With r.os Rat D r.tidOf (Recorded Q x) r.main x := by
  intro x Q steps ks
  obtain ⟨_,posts,starts,els,_⟩ := miss
  have launch : x.start r.main = some s := ite_eq_left rfl
  have lk : LaunchK r.os r.tidOf r.main x k := ⟨s,launch,init⟩
  have pos (i : Nat) (t : _root_.OSWitness.Machine.RunStep) (h : steps[i]? = some t) :
      ∃ c, cs[i]? = some c ∧ t = ⟨r.main,false,.cycle,c.start,c.post⟩ := by
    simp only [steps,List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨c,hc,eq⟩ := h
    exact ⟨c,hc,eq.symm⟩
  have idx (i : Nat) (bound : i ≤ cs.length) : cycleIdx steps i = i := by
    unfold cycleIdx
    rw [List.filter_eq_self.mpr ?_,List.length_take,show steps.length = cs.length by simp [steps],
      Nat.min_eq_left bound]
    intro t ht
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ht)
    rfl
  have state (i : Nat) (a b : CycleObs) (ha : cs[i]? = some a) (hb : cs[i+1]? = some b) :
      a.post = b.start := by
    have st := starts _ _ hb
    rw [List.getElem?_cons_succ,← posts,List.getElem?_map,ha] at st
    exact Option.some.inj st
  have atK (i : Nat) (hi : i ≤ cs.length) : ks[i]? = some k := by
    simp [ks,Nat.lt_succ_of_le hi]
  have seen : threadStates steps r.main = ys := by
    simp [threadStates,steps,List.filter_map,Function.comp_def]
    rw [List.filter_eq_self.mpr (by intros; rfl)]
    exact posts
  have run : SeqRunKWith r.os Rat D r.tidOf (Recorded Q x) r.main x k steps ks := by
    refine ⟨show ks.length = steps.length + 1 by simp [ks,steps],atK _ (Nat.zero_le _),⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
    · intro i t ht
      obtain ⟨c,hc,rfl⟩ := pos i t ht
      refine ⟨rfl,c,?_,rfl,?_⟩
      · rw [idx i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hc).choose)]
        exact (insertN_obs _ _).trans hc
      · rw [replay _ (List.mem_of_getElem? hc)]
    · intro t ht
      obtain ⟨c,hc,rfl⟩ := pos 0 t ht
      exact congrArg (·.mem) (Option.some.inj (starts 0 c hc)).symm
    · intro i t u ht hu
      obtain ⟨a,ha,rfl⟩ := pos i t ht
      obtain ⟨b,hb,rfl⟩ := pos _ u hu
      exact congrArg (·.mem) (state i a b ha hb).symm
    · intro i j t u ht hu lt _ between
      obtain ⟨a,ha,rfl⟩ := pos i t ht
      obtain ⟨b,hb,rfl⟩ := pos j u hu
      have eq : j = i+1 := by
        apply Classical.byContradiction
        intro h
        have bound := (List.getElem?_eq_some_iff.mp hu).choose
        have valid : i+1 < steps.length := by omega
        have hnext := List.getElem?_eq_getElem valid
        obtain ⟨c,hc,eq⟩ := pos _ _ hnext
        apply between (i+1) _ (by omega) (by omega) hnext
        rw [eq]
      subst j
      exact congrArg (·.regs) (state i a b ha hb).symm
    · intro i t a ht start first
      obtain ⟨c,hc,rfl⟩ := pos i t ht
      cases Option.some.inj (launch.symm.trans start)
      cases i with
      | zero => exact congrArg (·.regs) (Option.some.inj (starts 0 c hc)).symm
      | succ i =>
        have bound := (List.getElem?_eq_some_iff.mp ht).choose
        have zero := List.getElem?_eq_getElem (show 0 < steps.length by omega)
        obtain ⟨b,hb,eq⟩ := pos _ _ zero
        exact False.elim (first 0 _ (by omega) zero (by rw [eq]))
    · intro i t ht noneAt
      obtain ⟨c,_,rfl⟩ := pos i t ht
      exact absurd (launch.symm.trans noneAt) (by simp)
    · intro i t ht
      obtain ⟨c,_,rfl⟩ := pos i t ht
      rfl
    · intro i t _ _ _ _ ht atomic
      obtain ⟨c,_,rfl⟩ := pos i t ht
      contradiction
    · intro i t l ht _ hl
      obtain ⟨c,hc,_⟩ := pos i t ht
      have lt := (List.getElem?_eq_some_iff.mp hc).choose
      exact (atK (i+1) lt).trans ((atK i (Nat.le_of_lt lt)).symm.trans hl)
    · intro i t ht _
      obtain ⟨c,hc,rfl⟩ := pos i t ht
      exact ⟨els _ (List.mem_of_getElem? hc),el _ (List.mem_of_getElem? hc)⟩
  refine ⟨lk,run,seen,?_,fun _ => ⟨k,steps,ks,k,lk,ground,run,?_,?_,output⟩⟩
  · rw [show steps.length = cs.length by simp [steps]]
    exact idx _ (Nat.le_refl _)
  · rw [seen,show x.states r.main = ys from ite_eq_left rfl]
  · change List.getLast? (α := LinuxK) ks = some k
    rw [List.getLast?_eq_getElem?,show ks.length = cs.length+1 by simp [ks]]
    exact atK _ (Nat.le_refl _)

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
