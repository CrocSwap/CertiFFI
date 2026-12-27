/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCut
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

/-!
# Exercise a nonempty prefix and suffix on the T3N launch

Cut between the first two modeled launch cycles. The second PC is a
test marker only. This is neither a seal nor an assertion of Executes.
-/
open OSWitness.Deploy.MemLink (sealPos)
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History.CutChecks
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Programs.Signer.Function.Card.T3N
open CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
noncomputable section

private def cycles (s u v : State) : List _root_.OSWitness.Machine.RunStep :=
  [⟨0, false, .cycle, s, u⟩, ⟨0, false, .cycle, u, v⟩]

private theorem replay (m : PhysMem) (log : List Sail.ConcurrencyInterfaceV1.Event)
    (h : ∀ e ∈ log, CertiFFI.Card.Rules.Std.MemModel.Bridge.FetchOnly e) :
    replayWrites log m = m := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    have head := h e (by simp)
    have unchanged : applyEvent m e = m := by
      cases e <;> first | rfl | exact False.elim head
    unfold replayWrites
    rw [List.foldl_cons, unchanged]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem observe {s u : State} (step : Step Rat s u) (single : Prop) :
    ∃ c : CycleObs, c.start = s ∧
      {c.post with mem := replayWrites c.trace.log c.trace.mem} = u := by
  obtain ⟨c, start, post, _, recd⟩ := CertiFFI.Card.FetchOnly.record (step_run step) single step.events
  have mem : c.trace.mem = s.mem := congrArg (·.mem) start
  refine ⟨c, start, ?_⟩
  rw [replay _ _ (fun e h => (recd.2.2.2 e h).2), mem, post, ← step.carry.mem]

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {s u v : State} {k : LinuxK} {P : CycleProj}

private theorem two (D : DeploymentConstraints (linuxOS vvar vdso fa))
    {out : List (BitVec 8) × List (BitVec 8)}
    (el : s.regs.PSTATE.EL = 0#2) (a : Step Rat s u) (b : Step Rat u v)
    (rec : ∀ (i : Nat) (t : _root_.OSWitness.Machine.RunStep), (cycles s u v)[i]? = some t →
      Recorded P (runN 0 s [u, v] out) (cycles s u v) i t) :
    SeqRunKWith (linuxOS vvar vdso fa) Rat D id (Recorded P (runN 0 s [u, v] out))
      0 (runN 0 s [u, v] out) k (cycles s u v) [k, k, k] := by
  have index (i : Nat) (t : _root_.OSWitness.Machine.RunStep) (h : (cycles s u v)[i]? = some t) :
      (i = 0 ∧ t = ⟨0, false, .cycle, s, u⟩) ∨ (i = 1 ∧ t = ⟨0, false, .cycle, u, v⟩) := by
    match i with
    | 0 => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1 => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | _ + 2 => contradiction
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    have seen := rec _ _ ht
    rcases index _ _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, seen⟩
  · intro t h
    cases h
    rfl
  · intro i t t' h h'
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases h'
      rfl
    · contradiction
  · intro i j t t' h h' lt _ _
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases index _ _ h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | omega | rfl
  · intro i t z h start first
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases start
      rfl
    · exact absurd rfl (first 0 ⟨0,false,.cycle,s,u⟩ (by decide) rfl)
  · intro i t h start
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
  · intro i t h
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro i t _ _ _ _ h atomic
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
  · intro i t l h _ hk
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hk
  · intro i t h _
    rcases index _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨el, a.guards.1⟩
    · exact ⟨a.guards.1, b.guards.1⟩

example (D : DeploymentConstraints (linuxOS vvar vdso fa)) :
    ∃ (x : RealRun) (proj : CycleProj) (u v : State) (k : LinuxK) (kp vs : List LinuxK),
      SingleThread 0 x ∧ sealPos proj u.regs._PC x = some 1 ∧
      sealPos proj v.regs._PC x = none ∧
      SeqRunKWith (linuxOS vvar vdso fa) Rat D id (Recorded proj x)
        0 x k (cycles launch u v) [k, k, k] ∧
      PrefixView (linuxOS vvar vdso fa) Rat D id 0 x u k [u] kp ∧ kp.getLast? = some k ∧
      SeqRunKFromWith (linuxOS vvar vdso fa) Rat D id (RecordedFrom proj x 1) 0 u k
        [⟨0, false, .cycle, u, v⟩] [k, k] ∧
      SuffixViewAt (linuxOS vvar vdso fa) Rat D id 0 x u k [⟨0, false, .cycle, u, v⟩]
        [k, k] vs ∧ (linuxOS vvar vdso fa).Output k = x.output := by
  obtain ⟨u, v, _, a, b, _⟩ := launchSteps Rat
  let k := k0 (fun _ => none) 0
  let x := runN 0 launch [u, v] ((linuxOS vvar vdso fa).Output k)
  obtain ⟨c, hc, hc'⟩ := observe a (SingleThread 0 x)
  obtain ⟨d, hd, hd'⟩ := observe b (SingleThread 0 x)
  let proj := insertN ⟨fun _ _ => none⟩ x [c, d]
  have atObs (i : Nat) : proj.obs x i = [c, d][i]? := insertN_obs _ _
  have recs : ∀ (i : Nat) (t : _root_.OSWitness.Machine.RunStep), (cycles launch u v)[i]? = some t →
      Recorded proj x (cycles launch u v) i t := by
    intro i t ht
    match i with
    | 0 =>
      cases ht
      exact ⟨c, atObs 0, hc.symm, hc'.symm⟩
    | 1 =>
      cases ht
      exact ⟨d, atObs 1, hd.symm, hd'.symm⟩
    | _ + 2 => contradiction
  have sail : ∀ i t, Recorded proj x (cycles launch u v) i t → SailCycleV42 Rat t.pre t.post := by
    rintro i t ⟨z, seen, pre, post⟩
    change t.pre = z.start at pre
    rw [atObs] at seen
    rw [pre, post]
    generalize cycleIdx (cycles launch u v) i = j at seen
    match j with
    | 0 => cases seen; rw [hc, hc']; exact step_run a
    | 1 => cases seen; rw [hd, hd']; exact step_run b
    | _ + 2 => contradiction
  have ne : ∀ z : VA, z ≠ z + 4#64 := by
    intro z bad
    have diff := congrArg (· - z) bad
    rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at diff
    contradiction
  have hit : sealPos proj u.regs._PC x = some 1 := by
    refine sealPos_eq_some_iff.mpr ⟨⟨d, atObs 1, congrArg (·.regs._PC) hd⟩, ?_⟩
    intro m lt e he eq
    have : m = 0 := by omega
    subst m
    rw [atObs] at he
    cases he
    have pc : launch.regs._PC = u.regs._PC := (congrArg (·.regs._PC) hc.symm).trans eq
    exact ne _ (pc.trans a.carry.pc)
  have miss : sealPos proj v.regs._PC x = none := by
    refine sealPos_eq_none_iff.mpr ?_
    intro j z seen eq
    rw [atObs] at seen
    match j with
    | 0 =>
      cases seen
      have pc : launch.regs._PC = v.regs._PC := (congrArg (·.regs._PC) hc.symm).trans eq
      rw [b.carry.pc, a.carry.pc, BitVec.add_assoc] at pc
      have diff := congrArg (· - launch.regs._PC) pc
      rw [BitVec.sub_self, BitVec.add_comm launch.regs._PC, BitVec.add_sub_cancel] at diff
      exact (by decide : (0#64) ≠ 4#64 + 4#64) diff
    | 1 =>
      cases seen
      exact ne u.regs._PC (((congrArg (·.regs._PC) hd.symm).trans eq).trans b.carry.pc)
    | _ + 2 => cases seen
  have run := two (k := k) D el0_launch a b recs
  have init : OSWitness.Deploy.LaunchK (linuxOS vvar vdso fa) id 0 x k :=
    ⟨launch, rfl, init_k0 _ _ _ _ _⟩
  have pos : SegStart 0 ((cycles launch u v).take 1) ([k, k, k].take 2)
      (OSWitness.Standard.ownIdx 0 (cycles launch u v) 1) k :=
    before_cycle (records := [k,k,k]) (j := 1) rfl (.inr ⟨0, _, rfl, rfl, rfl, rfl⟩)
  obtain ⟨kp, vs, hp, last, _, suffix, view, _, output⟩ := views_at_cycle
    (j := 1) (n := 1) (c := d) (t := ⟨0,false,.cycle,u,v⟩) (kf := k)
    init run sail rfl rfl rfl rfl rfl rfl (atObs 1) rfl pos (by rw [hd]; rfl)
  rw [hd] at hp suffix view
  exact ⟨x, proj, u, v, k, kp, vs, runN_single _, hit, miss, run, hp, last, suffix, view, output⟩

end
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History.CutChecks
