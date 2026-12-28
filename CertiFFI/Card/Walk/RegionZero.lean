/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.FormReplay

/-! The run relation of a region with `BTYPE = 0` before every step, as it was stated before
`BranchOk`. In a region whose steps clear `BTYPE`, a run that starts with `BTYPE = 0` is the same in
both forms, so a statement that asks for `BTYPE = 0` at its start keeps its meaning. -/
open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region.EntryZero
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

structure Cursor (code : Text) (s : State) (pc : BitVec 64) (w : BitVec 32) : Prop where
  ready : Ready s pc w
  small : Small s
  bt : s.regs.PSTATE.BTYPE = 0#2
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  image : ∀ p v, code p v → FetchAt s p v

def At (E : Env) (pc : BitVec 64) (s : State) : Prop :=
  s.regs._PC = pc ∧ ∃ w, E.code pc w ∧ Cursor E.code s pc w

def Within (E : Env) (st : RunStep) : Prop :=
  st.pre.regs._PC ≠ E.ret ∧ E.region st.pre.regs._PC ∧
    OwnWritesView st.pre st.post (TagClosed E.writes) ∧
    ∃ w, Cursor E.code st.pre st.pre.regs._PC w

structure Run (E : Env) (n : Nat) (s t : State) : Prop where
  path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧ ∀ st ∈ xs, Within E st
  walk : Walks (seeReset s) (seeReset t)
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  extra : ExtraKept s.regs t.regs
  vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128
  frame : OwnWritesView s t (TagClosed E.writes)

variable {E : Env} {main n : Nat} {k l : LinuxK} {s t : State} {pc : BitVec 64} {w : BitVec 32}
  {xs : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source}

theorem cursor_iff {code : Text} :
    Cursor code s pc w ↔ Walk.Cursor code s pc w ∧ s.regs.PSTATE.BTYPE = 0#2 :=
  ⟨fun h => ⟨⟨h.ready,h.small,.inl h.bt,h.sep,h.image⟩,h.bt⟩,
    fun h => ⟨h.1.ready,h.1.small,h.2,h.1.sep,h.1.image⟩⟩

theorem at_iff : At E pc s ↔ Region.At E pc s ∧ s.regs.PSTATE.BTYPE = 0#2 := by
  constructor
  · rintro ⟨p,w,c,cur⟩
    exact ⟨⟨p,w,c,(cursor_iff.mp cur).1⟩,cur.bt⟩
  · rintro ⟨⟨p,w,c,cur⟩,z⟩
    exact ⟨p,w,c,cursor_iff.mpr ⟨cur,z⟩⟩

private theorem first (path : PathOf (cycleEdge main) k s xs ks os l t)
    (last : t.regs.PSTATE.BTYPE = 0#2) (each : ∀ p ∈ xs, Within E p) :
    s.regs.PSTATE.BTYPE = 0#2 := by
  cases path with
  | nil => exact last
  | cons pre _ _ =>
    obtain ⟨_,_,_,_,cur⟩ := each _ List.mem_cons_self
    exact pre ▸ cur.bt

theorem steps_iff (path : PathOf (cycleEdge main) k s xs ks os l t) (clears : E.clears)
    (start : s.regs.PSTATE.BTYPE = 0#2) (last : t.regs.PSTATE.BTYPE = 0#2) :
    (∀ p ∈ xs, Region.Within E p) ↔ ∀ p ∈ xs, Within E p := by
  constructor
  · intro each p hp
    obtain ⟨a,b,c,w,cur,_⟩ := each p hp
    exact ⟨a,b,c,w,cursor_iff.mpr ⟨cur,clearBefore path clears start each p hp⟩⟩
  · clear start
    induction path with
    | nil => intro _ p hp; cases hp
    | cons _ _ rest ih =>
      intro each p hp
      have tail := fun q hq => each q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hp with rfl | h
      · obtain ⟨a,b,c,w,cur⟩ := each _ List.mem_cons_self
        exact ⟨a,b,c,w,(cursor_iff.mp cur).1,fun _ => first rest last tail⟩
      · exact ih last tail p h

theorem run_iff (clears : E.clears) (start : s.regs.PSTATE.BTYPE = 0#2)
    (last : t.regs.PSTATE.BTYPE = 0#2) : Region.Run E n s t ↔ Run E n s t := by
  constructor
  · rintro ⟨path,a,b,c,d,e⟩
    refine ⟨fun main k => ?_,a,b,c,d,e⟩
    obtain ⟨xs,ks,os,p,len,each⟩ := path main k
    exact ⟨xs,ks,os,p,len,(steps_iff p clears start last).mp each⟩
  · rintro ⟨path,a,b,c,d,e⟩
    refine ⟨fun main k => ?_,a,b,c,d,e⟩
    obtain ⟨xs,ks,os,p,len,each⟩ := path main k
    exact ⟨xs,ks,os,p,len,(steps_iff p clears start last).mpr each⟩

end CertiFFI.Card.Walk.Region.EntryZero
end
