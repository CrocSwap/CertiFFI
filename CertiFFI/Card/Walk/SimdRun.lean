/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Simd
public import IsaWitness.Release.Export.TwoRunSimdControls
public import CertiFFI.Card.Walk.CallFrames

open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl extraKept_trans formAvoidsOkPL_append_left next_btype_s3)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Std.Simd (Bank KeepsControls bank)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region (Env At Within)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The vector result is in the reached snapshot. The mixed path keeps all
other guarantees of Region.Run, even across transient V8–V15 writes. -/
structure Run (E : Env) (n : Nat) (s t : State) : Prop where
  path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧ ∀ st ∈ xs, Within E st
  walk : Walks (seeReset s) (seeReset t)
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  extra : ExtraKept s.regs t.regs
  frame : OwnWritesView s t (TagClosed E.writes)

theorem Run.refl (E : Env) (s : State) : Run E 0 s s :=
  ⟨fun main k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩,
    .refl _, IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _, extraKept_refl _, fun _ _ _ => rfl⟩

theorem Run.append {E : Env} {i j : Nat} {s t u : State} (x : Run E i s t) (y : Run E j t u) :
    Run E (i + j) s u := by
  refine ⟨?_, x.walk.trans y.walk, agree_comp x.agree y.agree,
    extraKept_trans x.extra y.extra,
    fun q lo out => (y.frame q lo out).trans (x.frame q lo out)⟩
  intro main k
  obtain ⟨xs, _, _, p, len, each⟩ := x.path main k
  obtain ⟨ys, _, _, r, size, all⟩ := y.path main k
  obtain ⟨ms, ns, join⟩ := Table.concat p r
  refine ⟨xs ++ ys, ms, ns, join, by rw [List.length_append, len, size], ?_⟩
  intro st mem
  rcases List.mem_append.mp mem with h | h
  · exact each st h
  · exact all st h

/-- Lift a single uninterrupted user cycle into a one-step mixed run. -/
theorem Run.ofStep {E : Env} {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (good : E.Safe) (mem : E.code pc w) (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (walk : Walks (seeReset s) (seeReset t))
    (agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (extra : ExtraKept s.regs t.regs)
    (frame : OwnWritesView s t (TagClosed E.writes))
    (clear : E.clears → t.regs.PSTATE.BTYPE = 0#2) : Run E 1 s t := by
  refine ⟨?_, walk, agree, extra, frame⟩
  intro main k
  let st : RunStep := ⟨main, false, .cycle, s, t⟩
  have action : cycleEdge main k st .user k :=
    ⟨rfl, rfl, rfl, rfl, rfl, cyc.1, cur.ready.el, cyc.2.2.2⟩
  refine ⟨[st], [k, k], [.user], .cons rfl action (.nil _ _), rfl, ?_⟩
  intro x hx
  cases List.mem_singleton.mp hx
  exact ⟨atPC.symm ▸ good.miss pc w mem, atPC.symm ▸ good.region pc w mem,
    frame, w, atPC.symm ▸ cur, clear⟩

theorem Run.ofScalar {E : Env} {n : Nat} {s t : State} (r : Region.Run E n s t) : Run E n s t :=
  ⟨r.path, r.walk, r.agree, r.extra, r.frame⟩

theorem Run.toScalar {E : Env} {n : Nat} {s t : State} (r : Run E n s t)
    (same : bank t = bank s) : Region.Run E n s t :=
  ⟨r.path, r.walk, r.agree, r.extra, congrFun same, r.frame⟩

def Timed (n : Nat) (E : Env) (pc nextPC : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ t, RunG (UserCycle Rat fullInventory) n s t ∧
    Run E n s t ∧ At E nextPC t ∧ Q t

theorem contractTimedWith {P : State → Prop} {E : Env} (good : E.Safe) (det : OpStep.CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State} {a z : Snap}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (step : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atSnap s₀ a s → P s →
      ∃ t, Post E s t z) :
    Timed 1 E pc nextPC (fun s => atSnap s₀ a s ∧ P s) (atSnap s₀ z) := by
  rintro s ⟨atPC, w', mem', cur⟩ ⟨pre,gate⟩
  have heq := det pc w' w mem' mem
  subst w'
  obtain ⟨t, h⟩ := step s atPC cur pre gate
  have hp : t.regs._PC = nextPC := by rw [h.pc, atPC, hnext]
  have half : nextPC.getLsbD 55 = pc.getLsbD 55 := by
    rw [good.half nextMem, good.half mem]
  have codeFrame : ∀ q b, E.code q b → ∀ i < 4,
      el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i) := by
    intro q b hb i hi
    rw [el0ReadByte_seeReset]
    exact h.frame _ (good.codeByteLow hb hi) (good.clear q b hb i hi)
  obtain ⟨cur', walk⟩ := cur.advance hw h.cycle hp half nextMem codeFrame
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have agree := next_agree B (formAvoidsOkPL_append_left hw.av) h.cycle
  exact ⟨t, .succ h.cycle (.zero _), Run.ofStep good mem atPC cur h.cycle walk agree h.extra h.frame
      (fun _ => (next_btype_s3 B hw.av hw.ne h.cycle).trans cur.ready.next),
    ⟨hp,nextW,nextMem,cur'⟩, ⟨pre.1.1.trans walk,h.gpr,h.sp,h.flags,h.bytes⟩,
    h.vec, pre.2.2.next cur.ready.start hc h.cycle⟩

theorem contractTimed {E : Env} (good : E.Safe) (det : OpStep.CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State} {a z : Snap}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (step : ∀ s, s.regs._PC = pc → Cursor E.code s pc w → atSnap s₀ a s →
      ∃ t, Post E s t z) :
    Timed 1 E pc nextPC (atSnap s₀ a) (atSnap s₀ z) := by
  intro s start pre
  exact contractTimedWith (P := fun _ => True) (s₀ := s₀) (a := a) (z := z)
    good det mem nextMem hw hnext hc
    (fun t atPC cur input _ => step t atPC cur input) s start ⟨pre,trivial⟩

theorem liftScalar {E : Env} {pc nextPC : BitVec 64} {w : BitVec 32}
    {s₀ : State} {a z : OpStep.StateSnap} (v : Bank)
    (det : OpStep.CodeDet E.code) (mem : E.code pc w) (hc : KeepsControls w)
    (step : OpStep.Timed 1 E pc nextPC (OpStep.atSnap s₀ a) (OpStep.atSnap s₀ z)) :
    Timed 1 E pc nextPC (atSnap s₀ ⟨a,v⟩) (atSnap s₀ ⟨z,v⟩) := by
  intro s start pre
  obtain ⟨t,r,run,stop,out⟩ := step s start pre.1
  refine ⟨t,r,.ofScalar run,stop,out,(show bank t = bank s from funext run.vec).trans pre.2.1,?_⟩
  obtain ⟨_,w',mem',cur⟩ := start
  have heq := det pc w' w mem' mem
  subst w'
  cases r with
  | succ cyc rest =>
    cases rest
    exact pre.2.2.next cur.ready.start hc cyc

end CertiFFI.Card.Walk.Simd
end
