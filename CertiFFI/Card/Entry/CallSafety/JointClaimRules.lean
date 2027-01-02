/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
/-! Rules for a proof with the joint claim. Backwards: `Rest … h pc out` says "whoever stands at `pc` with the registers and memory of `out`, after the calls `h`, comes to a good end". Three steps:
  `Rest.own`     own instructions, a `pathK.body` of the tool
  `Rest.call`    over a BL to an assumed function, for EVERY answer that it may give
  `Rest.finish`  the return
and `Rest.ends` at the beginning. Only for functions without vector registers and exits, and for `quiet`. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Way LowFloats Home Site Behind Lent)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

theorem low_trans {a b c : State} (x : LowFloats a b) (y : LowFloats b c) : LowFloats a c := fun r l u => (y r l u).trans (x r l u)
theorem low_run {n : Nat} {a b : State} (r0 : Run E n a b) : LowFloats a b := by
  intro r _ _
  have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (r0.vec r)
  simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
  exact own

theorem Passed.way {n : Nat} {u v : State} (p : Passed fars E s h u)
    (noHeap : fars.any (·.outside.allocates) = false) (w : Way (Home E s) n u v) :
    Passed fars E s h v := by
  refine p.on (n := n) ?_
  intro main k
  obtain ⟨xs, ks, os, path, len, each⟩ := w main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  rintro st mem (home | inside)
  · exact each st mem home
  · exact Bool.false_ne_true (noHeap.symm.trans inside.1)

structure Sofar (fars : List Far) (E : Env) (s : State) (h : History) (u : State) : Prop where
  noHeap : fars.any (·.outside.allocates) = false
  passed : Passed fars E s h u
  floats : LowFloats s u
/-- Whoever stands at `pc` with registers and memory of `out`, after the calls `h`, comes to a good end. -/
def Rest (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (fars : List Far) (Done : History → State → Prop) (s : State) (h : History) (pc : BitVec 64) (out : StateSnap) (lands : List (BitVec 64) := []) : Prop :=
  ∀ u, Sofar fars E s h u → At E pc u → atSnap s out u → Sure false plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 Done h u

theorem Rest.start (here : At E pc s) (snap : atSnap s out s) (rest : Rest plan E scope fars Done s [] pc out lands) (noHeap : fars.any (·.outside.allocates) = false) : Sure false plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 Done [] s :=
  rest s ⟨noHeap, .start, fun _ _ _ => rfl⟩ here snap

/-- The same end, in the words of `Ends`. -/
theorem Rest.start_vector {Good : History → State → Prop} (rest : Rest plan E scope fars Good s [] pc out lands) (here : At E pc s) (snap : atSnap s out s) (noHeap : fars.any (·.outside.allocates) = false) :
    Sure false plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 (fun h t => ((false : Bool) = true → Simd.Enabled t) ∧ Good h t) [] s :=
  (Rest.start here snap rest noHeap).mono fun _ _ d => ⟨nofun, d⟩

/-- The beginning: what `WorksJoint` asks of a function with assumed ones, without exits and vector registers, after its premises are there. With `quiet` the bytes that our own steps may touch are the described areas. -/
theorem Rest.ends {all : List Area} {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → Rest plan E (InAreas all) (far :: more) (Good true) s [] pc out lands)
    (noHeap : (far :: more).any (·.outside.allocates) = false := by rfl) :
    Ends false (far :: more) false lands none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases lands <;> exact fun _ low link => (rest low link).start_vector here snap noHeap

/-- Own instructions. `path` is a `pathK.body` with its conditions filled in. -/
theorem Rest.own {next : BitVec 64} {after : StateSnap} {n : Nat} (path : RecordedContractN plan E scope n pc next (atSnap s out) (atSnap s after))
    (rest : Rest plan E scope fars Done s h next after lands) : Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩ (rest v ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet moved), low_trans sofar.floats (low_run moved)⟩ there snap')

/-- A certified run whose end depends on the way, above all a call of a PROVED function: `PathCall.call` gives the run, its record and the place behind the BL; `after` is what its claim says there. -/
theorem Rest.known (step : ∀ u, At E pc u → atSnap s out u → ∃ n v next after, Run E n u v ∧ Recorded plan E scope n u v ∧ At E next v ∧ atSnap s after v ∧ Rest plan E scope fars Done s h next after lands) :
    Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨n, v, next, after, moved, log, there, snap', rest⟩ := step u here snap
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩ (rest v ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet moved), low_trans sofar.floats (low_run moved)⟩ there snap')

/-- The return. `lr`: x30 holds again what it held at the entry. -/
theorem Rest.finish (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (lr : out.g[30] = s.regs.gpr[30])
    (post : ∀ t, t.regs._PC = E.ret → LowFloats s t → atSnap s out t → Done h t) : Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨_, placed⟩ := ret.placed
  obtain ⟨t, moved, stop, snap', log⟩ := Recorded.stepReturn (P := scope) (v := out) good det ret.code (by rwa [lr, link]) (lr.trans link) here snap placed
  exact .own (t := t) ⟨moved, .inl log⟩ (.done (post t stop (low_trans sofar.floats (low_run moved)) snap'))

/-- What must be known of our function at a BL to the assumed function number `k`. Everything but `stack`, `below` and `level` is about the program file. -/
structure CallSite (plan : AccessPlan) (E : Env) (fars : List Far) (s : State) (k : Nat) (pc target : BitVec 64) (room : Nat) (out : StateSnap) : Prop where
  far : ∃ f, fars[k]? = some f ∧ f.outside = .quiet ∧ f.entry.pointer = false ∧ f.target = target ∧ pc ∈ f.places .call
  row : Return.CallRow plan E pc target
  resume : ∃ w, E.code (pc + 4#64) w
  stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room
  below : out.sp.toNat < s.regs.SP_EL0.toNat
  level : out.sp.toNat % 16 = 0

/-- `Rest.call` from one state `u` before the BL: `rest` learns the run into the called function and the state `d` behind the call. `assume` is `Assumption.Holds` for this place. `rest`: for EVERY entry `v` and EVERY return `d` that the contract allows. Behind the call you know x19 to x29, the stack pointer, the memory and what the contract gives. -/
theorem Rest.callAt {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (site : CallSite plan E fars s k pc target room out) (owes : ∀ v, PathCall.Entry E target pc s out v → c.Owes room E v)
    {u : State} (sofar : Sofar fars E s h u) (here : At E pc u) (snap : atSnap s out u)
    (rest : ∀ v d w, PathCall.Entry E target pc s out v → Run E 1 u v → c.Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room out (c.Changes v) w →
      Sofar fars E s (⟨k, v, d, .none⟩ :: h) d → At E (pc + 4#64) d → atSnap s w d → Sure false plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 Done (⟨k, v, d, .none⟩ :: h) d) :
    Sure false plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 Done h u := by
  obtain ⟨f, some, quiet, name, aim, place⟩ := site.far
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det site.row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have entry : PathCall.Entry E target pc s out v := .ofEntered (u := u) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have height : v.regs.SP_EL0 = out.sp := ent.snap.2.2.1
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have goes : Goes E f.entry false target u v := by
    cases e : f.entry with
    | at_ d => exact calls
    | behind p => rw [e] at name; exact absurd name (by simp [Entry.pointer])
    | behindVar d => rw [e] at name; exact absurd name (by simp [Entry.pointer])
  have behaves := assume v ⟨u, sofar.passed, here, calls, snap.1.trans ent.snap.1⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume, by rw [height]; exact (site.stack.carry snap.1).carry ent.snap.1, by rw [height]; exact site.level⟩ (owes v entry)
  have below : v.regs.SP_EL0.toNat < s.regs.SP_EL0.toNat := by rw [height]; exact site.below
  refine .far (how := .call) some (by decide) (by rw [here.1]; exact place) (by rw [aim]; exact goes) (fun _ => ent.log) below (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d r came
  obtain rfl : r = Dealt.none := came.2
  obtain ⟨back, _⟩ : Library.Back c E room v d ∧ (signs = true → Pac.SameKey v d) := behaves.2 d .none came
  classical
  let w : StateSnap := ⟨d.regs.gpr, out.sp, none, fun q => if Untagged q then memory d q else out.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  refine rest v d w entry ent.run back.gives rfl plain ⟨rfl, ?_, ?_⟩
    ⟨sofar.noHeap, sofar.passed.back (how := .call) some (by decide) (by rw [here.1]; exact place)
      (by rw [aim]; exact goes) (by rw [quiet]; exact came), low_trans (low_trans sofar.floats (low_run ent.run)) back.float⟩ (link ▸ back.ready)
    ⟨snap.1.trans (ent.snap.1.trans back.walk), rfl, back.sp.trans height, trivial, fun q h => (plain q h).symm⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j, hj⟩ ne
  · intro q no far
    by_cases h : Untagged q
    · refine (plain q h).trans ((back.same q h no ?_).trans (ent.snap.2.2.2.2 q h))
      unfold Library.Stack
      rw [height]
      exact far
    · exact ite_eq_right h

/-- Over a BL. `assume` is `Assumption.Holds` for this place. `rest`: for EVERY entry `v` and EVERY return `d` that the contract allows. Behind the call you know x19 to x29, the stack pointer, the memory and what the contract gives. -/
theorem Rest.call {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (site : CallSite plan E fars s k pc target room out) (owes : ∀ v, PathCall.Entry E target pc s out v → c.Owes room E v)
    (rest : ∀ v d w, PathCall.Entry E target pc s out v → c.Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room out (c.Changes v) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) : Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  exact Rest.callAt good det assume site owes sofar here snap fun v d w entry _ gives eq mem behind => rest v d w entry gives eq mem behind d
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
