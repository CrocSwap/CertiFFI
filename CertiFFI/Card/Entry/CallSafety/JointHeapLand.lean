/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
/-! A register jump into own code AFTER a function that may make system calls or deal with blocks. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {own : Own} {Done Cut : History → State → Prop} {s origin : State} {h : History} {pc : BitVec 64} {out : StateSnap} {top : BitVec 64}

/-- The page of this place is not guarded. -/
def Unguarded (s : State) (q : BitVec 64) : Prop := el0FetchGuarded? (seeReset s) q = some false
/-- Carry the entry premise through the walk to the call and the promised return. -/
theorem PagesStay.over {v t : State} {base : BitVec 64} {ds : List Nat} {d : Nat}
    {blocks : Blocks} {rest : Prop} (kept : PagesStay (.system blocks) base ds v t rest)
    (named : d ∈ ds) (walk : Walks (seeReset origin) (seeReset v))
    (page : Unguarded origin (base + BitVec.ofNat 64 d)) :
    Unguarded t (base + BitVec.ofNat 64 d) := by
  cases ds with
  | nil => cases named
  | cons => exact kept.2 d named (walk.unguarded page)

/-- A run may be cut: up to `Cut` by the old rules, which know no landing; from there on in any way. -/
theorem Sure.cut {vectors : Bool} (way_ : Sure vectors plan (fun _ => E) scope fars [] top (fun h t => Done h t ∨ Cut h t) h s)
    (away : ∀ h t, Cut h t → t.regs._PC ≠ E.ret)
    (next : ∀ h t, Cut h t → Sure vectors plan (fun _ => E) scope fars lands top Done h t) : Sure vectors plan (fun _ => E) scope fars lands top Done h s := by
  have ends : ∀ {o : Outside} {v t : State} {r : Dealt} {w : Own} {k : History}, Returns o E v t r w k → v.regs.gpr[30] = E.ret → t.regs._PC = E.ret := by
    intro o v t r w k ret link
    cases o with
    | quiet => exact ret.1.1.1.trans link
    | system b => exact ret.1.1.trans link
  induction way_ with
  | done d => exact d.elim .done (next _ _)
  | own r _ ih => exact .own r ih
  | land l _ _ => obtain ⟨_, no, _⟩ := l.there; cases no
  | far a b c d e f g _ ih => exact .far a b c d e f g ih
  | last a b c d e f g i => exact .last a b c d e f g fun t r ret => (i t r ret).resolve_right fun cut => away _ _ cut (ends ret f)
  | farEnd a m b c d e f _ ih => exact .farEnd a m b c d e f ih
  | lastEnd a m b c d e f i => exact .lastEnd a m b c d e f fun t r ret => (i t r ret).resolve_right fun cut => away _ _ cut (ends ret f)

/-- The moment before a register jump: what the old rules know there. -/
structure Before (fars : List Far) (own : Own) (E : Env) (s origin : State) (pc : BitVec 64) (out : StateSnap) (h : History) (u : State) : Prop where
  so : BeforeHeap fars own E s origin h u
  here : At E pc u
  snap : atSnap origin out u
/-- The old rules end there. -/
theorem HeapRest.stop (cut : ∀ u, Before fars own E s origin pc out h u → Cut h u) : HeapRest plan E scope fars own (fun h t => Done h t ∨ Cut h t) s origin h pc out :=
  fun u so here snap => .done (.inr (cut u ⟨so, here, snap⟩))
theorem Before.away (good : E.Safe) {u : State} (b : Before fars own E s origin pc out h u) : u.regs._PC ≠ E.ret := by
  obtain ⟨w, code, _⟩ := b.here.2
  exact b.here.1 ▸ good.miss _ _ code

/-- One step from known code is no way into an assumed function. -/
theorem Passed.jump {u v : State} (p : Passed fars E s h u) (apart : NoFar plan fars) (good : E.Safe) {x} (row : plan pc = some x) (here : At E pc u) (step : Run (Through.anyBranch E) 1 u v) : Passed fars E s h v := by
  refine p.on (n := 1) ?_
  intro main k
  obtain ⟨xs, ks, os, path, len, _⟩ := step.path main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  cases path with
  | nil => cases len
  | cons first _ more =>
    cases more with
    | cons => simp at len
    | nil =>
      intro st mem bad
      obtain rfl := List.mem_singleton.mp mem
      rw [first] at bad
      obtain ⟨w, code, _⟩ := here.2
      rcases bad with home | ⟨_, f, mf, e⟩
      · exact good.miss _ _ code (here.1.symm.trans home.1)
      · exact apart f mf x (by rw [← e, here.1]; exact row)

/-- OVER THE JUMP, with an allocator in the header. `page`: known at `origin`, the entry or the last return. -/
theorem Before.landBr {target : BitVec 64} {rn : BitVec 5} {d : Nat} {u : State} (b : Before fars own E s origin pc out h u) (good : E.Safe) (det : CodeDet E.code) (apart : NoFar plan fars) (code : E.code pc (Branch.BR.encode ⟨rn⟩)) (placed : plan pc = some (.br ⟨rn⟩, d))
    (there : ∃ w, E.code target w) (register : rn.toNat < 31) (holds : out.g[rn.toNat] = target) (named : target ∈ lands) (page : Unguarded origin target)
    (away : ∀ h t, Cut h t → t.regs._PC ≠ E.ret) (next : ∀ h t, Cut h t → Sure false plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h t)
    (rest : HeapRest plan E scope fars own (fun h t => Done h t ∨ Cut h t) s origin h target { out with fl := none }) : Sure false plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h u := by
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBr good det code there register holds b.here b.snap
  have at_ : At E target v := landed_br jumps.there (walk.unguarded page)
  refine .land (v := v) ⟨⟨rn, d, .inl ⟨by rw [b.here.1]; exact placed, by rw [b.here.1]; exact code⟩⟩, jumps.step, _, named, at_⟩ (Sure.cut (rest v ⟨b.so.passed.jump apart good placed b.here jumps.step, low_trans b.so.floats (low_run jumps.step), b.so.stays⟩ at_ ?_) away next)
  exact ⟨walk, regs, height, trivial, mem⟩

/-- A call into known code writes the address after the call into x30. -/
theorem Before.landBlr {target : BitVec 64} {rn : BitVec 5} {d : Nat} {u : State} (b : Before fars own E s origin pc out h u) (good : E.Safe) (det : CodeDet E.code) (apart : NoFar plan fars) (code : E.code pc (Branch.BLR.encode ⟨rn⟩)) (placed : plan pc = some (.blr ⟨rn⟩, d))
    (there : ∃ w, E.code target w) (register : rn.toNat < 31) (holds : out.g[rn.toNat] = target) (named : target ∈ lands) (page : Unguarded origin target)
    (away : ∀ h t, Cut h t → t.regs._PC ≠ E.ret) (next : ∀ h t, Cut h t → Sure false plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h t)
    (rest : HeapRest plan E scope fars own (fun h t => Done h t ∨ Cut h t) s origin h target { out with g := out.g.set 30 (pc + 4#64) (by decide), fl := none }) : Sure false plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h u := by
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBlr good det code there register holds b.here b.snap
  have at_ : At E target v := jumps.there.at_ (walk.unguarded page)
  refine .land (v := v) ⟨⟨rn, d, .inr ⟨by rw [b.here.1]; exact placed, by rw [b.here.1]; exact code⟩⟩, jumps.step, _, named, at_⟩ (Sure.cut (rest v ⟨b.so.passed.jump apart good placed b.here jumps.step, low_trans b.so.floats (low_run jumps.step), b.so.stays⟩ at_ ?_) away next)
  exact ⟨walk, regs, height, trivial, mem⟩

/-- A known callee returns to the instruction after the BLR. -/
theorem HeapRest.retOwn {target : BitVec 64} (apart : NoFar plan fars) (good : E.Safe)
    (det : CodeDet E.code) (ret : Return.RetRow plan E pc) (there : ∃ w, E.code target w)
    (lr : out.g[30] = target) (rest : HeapRest plan E scope fars own Done s origin h target out) :
    HeapRest plan E scope fars own Done s origin h pc out := .known apart rfl fun u here snap => by
  obtain ⟨v, moved, at_, same, log⟩ := Return.internal (scope := scope h) good det ret there here snap lr
  exact ⟨1, v, target, out, moved, log, at_, same, rest⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
