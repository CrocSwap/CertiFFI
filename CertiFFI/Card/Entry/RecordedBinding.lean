/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedJoin

/-! Bind generated block soundness proofs and ABI admissions to existing
entry and exit predicates. The first state argument denotes the original
function entry, even when a call site has a different local snapshot. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.RecordedContract
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc next target : BitVec 64} {P Q : State → Prop} {align : Nat}

variable {Args : Type}

/-- Accept the generated block soundness interface without importing a program. -/
theorem ofWP {n : Nat} {wp : (State → Prop) → State → Prop}
    (sound : ∀ (R : State → Prop) (s : State), At E pc s → wp R s →
      ∃ t, Run E n s t ∧ At E next t ∧ R t ∧ Recorded plan E scope n s t)
    (applyWP : ∀ s, At E pc s → P s → wp Q s) :
    RecordedContract plan E scope pc next P Q := by
  intro s start h
  exact ⟨n,sound Q s start (applyWP s start h)⟩

/-- A schedule contains block, call and loop edges. Its last cursor is
the RET instruction itself. Keep the original entry in every invariant. -/
theorem ofDescription (ready : Args → State → Prop) (pre post : Args → State → State → Prop)
    (atPC : Nat → BitVec 64) (inv : Args → State → Nat → State → Prop) (len : Nat)
    (init : ∀ a s, At E (atPC 0) s → ready a s → pre a s s → inv a s 0 s)
    (edge : ∀ a s, At E (atPC 0) s → ready a s → pre a s s → ∀ i < len,
      RecordedContract plan E scope (atPC i) (atPC (i+1)) (inv a s i) (inv a s (i+1)))
    (finish : ∀ a s, At E (atPC 0) s → ready a s → pre a s s →
      ∀ t, At E (atPC len) t → inv a s len t → post a s t)
    (a : Args) (s : State) :
    RecordedContract plan E scope (atPC 0) (atPC len)
      (fun u => u = s ∧ ready a u ∧ pre a s u) (post a s) := by
  rintro _ start ⟨rfl,hr,h⟩
  obtain ⟨n,t,run,stop,out,log⟩ :=
    chain atPC (inv a _) len (edge a _ start hr h) _ start (init a _ start hr h)
  exact ⟨n,t,run,stop,finish a _ start hr h t stop out,log⟩

/-- Bind actual child arguments at the caller snapshot. The child proof
covers its internal return and uses the post-BL state as original entry. -/
theorem callReady {w : BitVec 32} {imm : BitVec 26} {s₀ : State} {snap : StateSnap}
    (args : State → Args) (ready : Args → State → Prop) (pre post : Args → State → State → Prop)
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (placed : plan pc = some (.bl imm,align)) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (bind : ∀ u v, At E pc u → atSnap s₀ snap u → BlPost u v imm → Run E 1 u v →
      ready (args u) v)
    (semantic : ∀ u v, At E pc u → atSnap s₀ snap u → BlPost u v imm → Run E 1 u v →
      At E target v → ready (args u) v → pre (args u) v v)
    (child : ∀ u v, At E pc u → atSnap s₀ snap u → BlPost u v imm → Run E 1 u v →
      At E target v → RecordedContract plan E scope target (pc + 4#64)
        (fun t => t = v ∧ ready (args u) t ∧ pre (args u) v t) (post (args u) v))
    (resume : ∀ u v t, At E pc u → atSnap s₀ snap u → BlPost u v imm → Run E 1 u v →
      At E target v → ∀ n, Run E n v t → At E (pc + 4#64) t → post (args u) v t → Q t) :
    RecordedContract plan E scope pc (pc + 4#64) (atSnap s₀ snap) Q := by
  refine call (childPre := fun u v t => t = v ∧ ready (args u) t ∧ pre (args u) v t)
    (childPost := fun u v => post (args u) v) good det site placed plain ?_ child resume
  intro u v start h bp run cursor
  have r := bind u v start h bp run
  exact ⟨rfl,r,semantic u v start h bp run cursor r⟩

/-- Transport facts such as translation stability along the actual recorded
run. This allows an exit predicate to omit facts already supplied by Run. -/
theorem postRun {R : State → Prop} (body : RecordedContract plan E scope pc target P Q)
    (out : ∀ s, At E pc s → P s → ∀ n t, Run E n s t → At E target t → Q t → R t) :
    RecordedContract plan E scope pc target P R := by
  intro s start h
  obtain ⟨n,t,run,stop,q,log⟩ := body s start h
  exact ⟨n,t,run,stop,out s start h n t run stop q,log⟩

/-- Instantiate a pre-RET description with a concrete entry and recover the
external return snapshot. No fetch from the external link is needed. -/
theorem instantiateRun {a : Args} {s : State} {ready : Args → State → Prop}
    {pre post : Args → State → State → Prop} {A : StateSnap → Prop}
    (body : RecordedContract plan E scope pc target
      (fun u => u = s ∧ ready a u ∧ pre a s u) (post a s))
    (extract : ∀ n t, Run E n s t → post a s t → holds s A t)
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code target retX30Word)
    (placed : plan target = some (.ret retX30Fields,align))
    (low : E.ret.toNat < 2^55) (link : ∀ v, A v → v.g[30] = E.ret)
    (start : At E pc s) (r : ready a s) (h : pre a s s) :
    ∃ n t, Run E n s t ∧ t.regs._PC = E.ret ∧ holds s A t ∧ Recorded plan E scope n s t := by
    refine terminal (postRun body ?_) good det mem placed low link start ⟨rfl,r,h⟩
    rintro u _ ⟨eq,_,_⟩ n t run _ q
    subst u
    exact extract n t run q

/-- Instantiate a pre-RET description with a concrete entry and recover the
external return snapshot. No fetch from the external link is needed. -/
theorem instantiate {a : Args} {s : State} {ready : Args → State → Prop}
    {pre post : Args → State → State → Prop} {A : StateSnap → Prop}
    (body : RecordedContract plan E scope pc target
      (fun u => u = s ∧ ready a u ∧ pre a s u) (post a s))
    (extract : ∀ t, post a s t → holds s A t)
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code target retX30Word)
    (placed : plan target = some (.ret retX30Fields,align))
    (low : E.ret.toNat < 2^55) (link : ∀ v, A v → v.g[30] = E.ret)
    (start : At E pc s) (r : ready a s) (h : pre a s s) :
    ∃ n t, Run E n s t ∧ t.regs._PC = E.ret ∧ holds s A t ∧ Recorded plan E scope n s t :=
  instantiateRun body (fun _ t _ => extract t) good det mem placed low link start r h

end CertiFFI.Card.Entry.RecordedContract
end
