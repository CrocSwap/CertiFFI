/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointSystemRules
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.Return

/-! Rules for a function that calls functions of its own program, which Lean knows, beside assumed ones.
Steps between known functions inside `HeapRest`: the BL, the jump at the end, the RET. Each asks `away`: if some assumed function allocates, the instruction is not the first one of an assumed function. `away_noHeap` gives it when none allocates, `NoFar.away` when the plan has a row there.
For longer ways of our own code: `heapRest_own` without an allocator, `HeapRest.path` with one.
After a call that may make system calls: memory of ours can be read and written again, also what the called function has just filled. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop}
  {fars : List Far} {own : Own} {Done : History → State → Prop}
  {s origin : State} {h : History} {pc target : BitVec 64} {out : StateSnap}

theorem away_noHeap (noHeap : fars.any (·.outside.allocates) = false) :
    fars.any (·.outside.allocates) = true → ∀ f ∈ fars, pc ≠ f.target :=
  fun yes => absurd (noHeap.symm.trans yes) Bool.false_ne_true

theorem NoFar.away {x : Listing.Op × Nat} (apart : NoFar plan fars) (row : plan pc = some x) :
    fars.any (·.outside.allocates) = true → ∀ f ∈ fars, pc ≠ f.target :=
  fun _ f mem same => apart f mem x (same ▸ row)

/-- One step of our own. Only the state in which it begins counts. -/
theorem Passed.step {u t : State} (passed : Passed fars E s h u) (here : u.regs._PC = pc)
    (away : fars.any (·.outside.allocates) = true → ∀ f ∈ fars, pc ≠ f.target)
    (way : Library.Way (Library.Home E s) 1 u t) : Passed fars E s h t := by
  refine passed.on (n := 1) ?_
  intro main k
  obtain ⟨xs, ks, os, path, len, each⟩ := way main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  rintro st mem (home | ⟨some, f, known, at_⟩)
  · exact each st mem home
  · have pre : st.pre = u := by
      cases path with
      | nil => cases mem
      | cons first _ more =>
        cases more with
        | nil => rw [List.mem_singleton.mp mem]; exact first
        | cons _ _ _ => simp at len
    rw [pre, here] at at_
    exact away some f known at_

/-- One recorded step of our own inside `HeapRest`. -/
theorem heapRest_step {next : BitVec 64} {after : StateSnap}
    (away : fars.any (·.outside.allocates) = true → ∀ f ∈ fars, pc ≠ f.target)
    (path : RecordedContractN plan E (scope h) 1 pc next (atSnap origin out) (atSnap origin after))
    (rest : HeapRest plan E scope fars own Done s origin h next after) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact .own (n := 1) (t := v) ⟨moved, .inl log⟩
    (rest v ⟨prev.passed.step here.1 away (Library.quiet moved), low_trans prev.floats (low_run moved), prev.stays⟩ there snap')

/-- The BL to a function that Lean knows. -/
theorem heapRest_own_bl
    (away : fars.any (·.outside.allocates) = true → ∀ f ∈ fars, pc ≠ f.target)
    (good : E.Safe) (det : CodeDet E.code) (row : Return.CallRow plan E pc target)
    (rest : HeapRest plan E scope fars own Done s origin h target (Return.link pc out)) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  refine heapRest_step away (next := target) (after := Return.link pc out) (fun u here snap => ?_) rest
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  exact ⟨v, ent.run, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.log⟩

/-- The jump (`B`) with which one known function ends and the next one begins. -/
theorem heapRest_own_jump {base childBase : BitVec 64} {t child : Listing.Text} {width childWidth : Nat → Nat} {i : Nat}
    (away : fars.any (·.outside.allocates) = true → ∀ f ∈ fars, Layout.pc base t i ≠ f.target)
    (caller : Layout.Placed plan E base t width) (callee : Layout.Placed plan E childBase child childWidth) (live : 0 < child.count)
    (good : E.Safe) (det : CodeDet E.code) (ok : KnownCall.tailOK base t i (Layout.pc childBase child 0) = true)
    (rest : HeapRest plan E scope fars own Done s origin h (Layout.pc childBase child 0) { out with fl := none }) :
    HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out := by
  refine heapRest_step away (next := Layout.pc childBase child 0) (after := { out with fl := none }) (fun u here snap => ?_) rest
  obtain ⟨v, moved, log, there, after⟩ := KnownCall.tail caller callee live good det ok here snap
  exact ⟨v, moved, there, after, log⟩

/-- The RET of a known function, back into known code. -/
theorem heapRest_own_ret
    (away : fars.any (·.outside.allocates) = true → ∀ f ∈ fars, pc ≠ f.target)
    (good : E.Safe) (det : CodeDet E.code) (row : Return.RetRow plan E pc)
    (code : ∃ w, E.code target w) (link : out.g[30] = target)
    (rest : HeapRest plan E scope fars own Done s origin h target out) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  heapRest_step away (next := target) (after := out) (fun _ here snap => Return.internal good det row code here snap link) rest

/-- After a call that may make system calls: memory that a called function has just filled can be read. `view` is what `Gives` says of a written block. -/
theorem readOK_filled {now : State} {V : Bytes} {p : BitVec 64} {k : Nat} {x : BitVec (k * 8)} (view : Versions.wordView V p k x)
    (normal : ∀ j < k, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + BitVec.ofNat 64 j)) (low : p.toNat + k ≤ 2 ^ 55)
    (stays : StaysFor own.leaves s now) (notOwn : ∀ j < k, ¬ own.whole (p + BitVec.ofNat 64 j)) : ReadOK now V p k x :=
  ⟨view, fun j lt => stays.normal _ (.inl (notOwn j lt)) (normal j lt), low⟩

/-- What could be written at the start can still be written. -/
theorem writeOK_after_system {now : State} {p : BitVec 64} {k : Nat} (init : WriteOK E s p k)
    (stays : StaysFor own.leaves s now) (notOwn : ∀ j < k, ¬ own.whole (p + BitVec.ofNat 64 j)) : WriteOK E now p k :=
  ⟨stays.write p k (fun j lt => .inl (notOwn j lt)) init.access, init.inW⟩

/-- The same with normal memory. -/
theorem writeNormalOK_after_system {now : State} {p : BitVec 64} {k : Nat} (init : WriteNormalOK E s p k)
    (stays : StaysFor own.leaves s now) (notOwn : ∀ j < k, ¬ own.whole (p + BitVec.ofNat 64 j)) : WriteNormalOK E now p k :=
  ⟨writeOK_after_system init.toWriteOK stays notOwn, fun j lt => stays.normal _ (.inl (notOwn j lt)) (init.normal j lt)⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
