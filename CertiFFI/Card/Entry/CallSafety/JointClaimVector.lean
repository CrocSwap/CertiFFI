/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.SimdCompare
import CertiFFI.Card.Entry.CallSafety.SimdLift
import IsaWitness.Release.Export.TwoRunFpValueRegisterBits
/-! The rules of JointClaimRules.lean for a function that works with doubles (`Vectors.float`) and calls assumed functions. `RestFp … h pc x` is `Rest` for a state that also names the 32 vector registers (`x.v`), and FPCR = 0 holds
there (`SimdRecord.atFp`). The steps:
  `RestFp.own`     a step or a way with vector instructions, a `vectorK.step` of the tool
  `RestFp.scalar`  own instructions without vector registers, a `pathK.body` of the tool
  `RestFp.known`   a call of a PROVED function that leaves the vector registers alone
  `RestFp.call`    over a BL to an assumed function, for EVERY answer that it may give, also in v0
  `RestFp.into`    over a BL into a function of ours that calls assumed ones itself, and `RestFp.back` its return
  `RestFp.finish`  the return
and `RestFp.ends` at the beginning. Of the vector registers an assumed function keeps only the lower halves of v8 to v15.
NOT FOR: functions with `Vectors.used` (their claim does not ask for FPCR = 0) or `Vectors.kept` (take JointClaimRules.lean); functions with exits, or that end with a jump; assumed functions with system calls (`Outside.system`) or behind a pointer. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Way LowFloats Home Behind)
open CertiFFI.Card.Entry.CallSafety.SimdRecord (atFp)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc next : BitVec 64} {x y : Simd.Snap}

/-- Certified vector instructions, too, never stand at the own return before their end. -/
theorem way_vector {n : Nat} {u t : State} (log : SimdRecord.Log plan E scope n u t) : Way (Home E s) n u t := fun main k => by
  obtain ⟨xs, ks, os, p, len, each⟩ := log.visits main k
  exact ⟨xs, ks, os, p, len, fun st mem d => (each st mem).1.1 d.1⟩

theorem low_of_frame {s t : State} (f : Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank t)) : LowFloats s t := fun r lo hi => by
  have e : (IsaWitness.Std.Simd.bank t r).extractLsb' 0 64 = (IsaWitness.Std.Simd.bank s r).extractLsb' 0 64 := f r lo hi
  rwa [IsaWitness.Release.Export.FpValue.bank_low, IsaWitness.Release.Export.FpValue.bank_low] at e

theorem frame_of_low {s t : State} (f : LowFloats s t) : Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank t) := fun r lo hi => by
  show (IsaWitness.Std.Simd.bank t r).extractLsb' 0 64 = (IsaWitness.Std.Simd.bank s r).extractLsb' 0 64
  rw [IsaWitness.Release.Export.FpValue.bank_low, IsaWitness.Release.Export.FpValue.bank_low]
  exact f r lo hi

/-- Whoever stands at `pc` with the registers, memory and vector registers of `x` and with FPCR = 0, after the calls `h`, comes to a good end. -/
def RestFp (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (fars : List Far) (Done : History → State → Prop) (s : State) (h : History) (pc : BitVec 64) (x : Simd.Snap) (lands : List (BitVec 64) := []) : Prop :=
  ∀ u, (fars.any (·.outside.allocates) = false ∧ Passed fars E s h u) → At E pc u → atFp s x u → Sure true plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 Done h u

/-- The beginning: what `WorksJoint` asks of such a function, after its premises are there. -/
theorem RestFp.ends {all : List Area} {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} {out : StateSnap} (here : At E pc s) (snap : atSnap s out s) (fp : s.regs.FPCR = 0#64)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → RestFp plan E (InAreas all) (far :: more) (fun h t => Simd.Enabled t ∧ Good true h t) s [] pc ⟨out, IsaWitness.Std.Simd.bank s⟩ lands)
    (noHeap : (far :: more).any (·.outside.allocates) = false := by rfl) :
    Ends true (far :: more) false lands none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases lands <;> exact fun enabled low link => (rest low link s ⟨noHeap, .start⟩ here ⟨⟨snap, rfl, enabled rfl⟩, fp⟩).mono fun _ _ d => ⟨fun _ => d.1, d.2⟩

/-- A step or a way with vector instructions. -/
theorem RestFp.own {n : Nat} (path : SimdRecord.Contract plan E scope n pc next (atFp s x) (atFp s y)) (rest : RestFp plan E scope fars Done s h next y lands) : RestFp plan E scope fars Done s h pc x lands := by
  intro u ⟨noHeap, passed⟩ here snap
  obtain ⟨v, log, there, snap'⟩ := path u here snap
  exact .own (n := n) (t := v) log (rest v ⟨noHeap, passed.way noHeap (way_vector log)⟩ there snap')

/-- Own instructions without vector registers. `ok` is `keeps` of the generated file, `path` a `pathK.body` with its conditions filled in, for every plan with this listing. -/
theorem RestFp.scalar {base : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {n : Nat} {a z : StateSnap} {v : IsaWitness.Std.Simd.Bank} (l : Layout.Placed plan E base text width)
    (ok : ((List.range text.count).all fun i => SimdRecord.keepsVectors (text.op i)) = true)
    (path : ∀ plan, Layout.Placed plan E base text width → RecordedContractN plan E scope n pc next (atSnap s a) (atSnap s z))
    (rest : RestFp plan E scope fars Done s h next ⟨z, v⟩ lands) : RestFp plan E scope fars Done s h pc ⟨a, v⟩ lands :=
  .own (SimdRecord.withFp (SimdRecord.Contract.lift l ok path v)) rest

/-- A certified run whose end depends on the way, above all a call of a PROVED function without vector instructions: `PathCall.call` gives the run and its record, for the plan `onlyIn fs plan`. `fs`: our function, the called one, and all that it reaches. -/
theorem RestFp.known {fs : List Code} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true)
    (step : ∀ u, At E pc u → atSnap s x.core u → ∃ n v next after, Run E n u v ∧ Recorded (onlyIn fs plan) E scope n u v ∧ At E next v ∧ atSnap s after v ∧ RestFp plan E scope fars Done s h next ⟨after, x.v⟩ lands) :
    RestFp plan E scope fars Done s h pc x lands := by
  intro u ⟨noHeap, passed⟩ here snap
  obtain ⟨n, v, next, after, moved, log, there, snap', rest⟩ := step u here snap.1.1
  exact .own (n := n) (t := v) (SimdRecord.Log.ofScalar moved (recorded_wider log)) (rest v ⟨noHeap, passed.way noHeap (Library.quiet moved)⟩ there
    ⟨⟨snap', (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext moved.vec).trans snap.1.2.1, SimdRecord.enabledRecorded log (kept_onlyIn loaded kept) snap.1.2.2⟩, moved.extra.1.trans snap.2⟩)

/-- The return. `lr`: x30 holds again what it held at the entry. `frame`: so do the lower halves of v8 to v15. -/
theorem RestFp.finish {base : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {i : Nat} (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code) (ok : Layout.retOK text i = true)
    (low : E.ret.toNat < 2^55) (lr : x.core.g[30] = E.ret) (frame : Simd.Frame (IsaWitness.Std.Simd.bank s) x.v)
    (post : ∀ t, t.regs._PC = E.ret → LowFloats s t → atFp s x t → Done h t) : RestFp plan E scope fars Done s h (Layout.pc base text i) x lands := by
  intro u _ here snap
  have row := Layout.checkedRet loaded ok
  obtain ⟨_, placed⟩ := row.placed
  obtain ⟨t, ret, stop, result, trace⟩ := Recorded.stepReturn (P := scope) (v := x.core) good det row.code (by rwa [lr]) lr here snap.1.1 placed
  have all : Simd.atSnap s x t := SimdRecord.scalarSnap (OSWitness.Standard.v1QuietK 0 0) det row.code (Or.inl ⟨SimdRecord.retNoRaise, SimdRecord.retKeepsControls⟩) here ret snap.1 result
  exact .own (t := t) (SimdRecord.Log.ofScalar ret trace) (.done (post t stop (low_of_frame (all.2.1 ▸ frame)) ⟨all, ret.extra.1.trans snap.2⟩))

/-- Over a BL to an assumed function. `assume`, `site` and `rest` as in `Rest.call`; besides, `v` still has our vector registers, and behind the call you know those of the return `d`: `lane d 0 64` is what the contract gives as the result in v0.
`still`: `Assumption.contract` says so for a function with `Vectors.float`. `fs` holds our own function. -/
theorem RestFp.call {fs : List Code} {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code)
    (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (site : CallSite (onlyIn fs plan) E fars s k pc target room x.core)
    (owes : ∀ v, PathCall.Entry E target pc s x.core v → IsaWitness.Std.Simd.bank v = x.v → v.regs.FPCR = 0#64 → c.Owes room E v)
    (still : ∀ v d, c.Gives v d → Simd.Enabled v → v.regs.FPCR = 0#64 → Simd.Enabled d ∧ d.regs.FPCR = 0#64)
    (rest : ∀ v d w, PathCall.Entry E target pc s x.core v → IsaWitness.Std.Simd.bank v = x.v → c.Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room x.core (c.Changes v) w →
      Simd.Frame x.v (IsaWitness.Std.Simd.bank d) → RestFp plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) ⟨w, IsaWitness.Std.Simd.bank d⟩ lands) : RestFp plan E scope fars Done s h pc x lands := by
  intro u ⟨noHeap, passed⟩ here full
  have snap := full.1.1
  obtain ⟨f, some, quiet, name, aim, place⟩ := site.far
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det site.row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have entry : PathCall.Entry E target pc s x.core v := .ofEntered (u := u) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have bank : IsaWitness.Std.Simd.bank v = x.v := (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext ent.run.vec).trans full.1.2.1
  have enabled : Simd.Enabled v := SimdRecord.enabledRecorded ent.log (kept_onlyIn loaded kept) full.1.2.2
  have fp : v.regs.FPCR = 0#64 := ent.run.extra.1.trans full.2
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have height : v.regs.SP_EL0 = x.core.sp := ent.snap.2.2.1
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have goes : Goes E f.entry false target u v := by
    cases e : f.entry with
    | at_ d => exact calls
    | behind p => rw [e] at name; exact absurd name (by simp [Entry.pointer])
    | behindVar d => rw [e] at name; exact absurd name (by simp [Entry.pointer])
  have behaves := assume v ⟨u, passed, here, calls, snap.1.trans ent.snap.1⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume, by rw [height]; exact (site.stack.carry snap.1).carry ent.snap.1, by rw [height]; exact site.level⟩ (owes v entry bank fp)
  have below : v.regs.SP_EL0.toNat < s.regs.SP_EL0.toNat := by rw [height]; exact site.below
  refine .far (how := .call) some (by decide) (by rw [here.1]; exact place) (by rw [aim]; exact goes) (fun _ => recorded_wider ent.log) below (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d r came
  obtain rfl : r = Dealt.none := came.2
  obtain ⟨back, _⟩ : Library.Back c E room v d ∧ (signs = true → Pac.SameKey v d) := behaves.2 d .none came
  obtain ⟨on, zero⟩ := still v d back.gives enabled fp
  classical
  let w : StateSnap := ⟨d.regs.gpr, x.core.sp, none, fun q => if Untagged q then memory d q else x.core.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  refine rest v d w entry bank back.gives rfl plain ⟨rfl, ?_, ?_⟩ (bank ▸ frame_of_low back.float) d
    ⟨noHeap, passed.back (how := .call) some (by decide) (by rw [here.1]; exact place)
      (by rw [aim]; exact goes) (by rw [quiet]; exact came)⟩ (link ▸ back.ready)
    ⟨⟨⟨snap.1.trans (ent.snap.1.trans back.walk), rfl, back.sp.trans height, trivial, fun q h => (plain q h).symm⟩, rfl, on⟩, zero⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [ent.snap.2.1]
    exact Return.link_arg pc _ ⟨j, hj⟩ ne
  · intro q no far
    by_cases h : Untagged q
    · refine (plain q h).trans ((back.same q h no ?_).trans (ent.snap.2.2.2.2 q h))
      unfold Library.Stack
      rw [height]
      exact far
    · exact ite_eq_right h

/-- Over a BL into a function of ours that calls assumed functions itself, so that `RestFp.known` can't take it: its instructions follow, up to `RestFp.back`. -/
theorem RestFp.into {fs : List Code} {target : BitVec 64} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code) (row : Return.CallRow (onlyIn fs plan) E pc target)
    (rest : RestFp plan E scope fars Done s h target ⟨Return.link pc x.core, x.v⟩ lands) : RestFp plan E scope fars Done s h pc x lands :=
  .known loaded kept fun u here snap => by
    obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
    exact ⟨1, v, target, _, ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, rest⟩

/-- The return of such a function, behind the BL. -/
theorem RestFp.back {fs : List Code} {target : BitVec 64} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code) (row : Return.RetRow (onlyIn fs plan) E pc) (there : ∃ w, E.code target w)
    (lr : x.core.g[30] = target) (rest : RestFp plan E scope fars Done s h target x lands) : RestFp plan E scope fars Done s h pc x lands :=
  .known loaded kept fun _ here snap => by
    obtain ⟨v, moved, stop, after, log⟩ := Return.internal (scope := scope) good det row there here snap lr
    exact ⟨1, v, target, _, moved, log, stop, after, rest⟩

/-- What `Assumption.contract` says to a function with doubles: this is `still` in `RestFp.call`. -/
theorem Assumption.still {a : Assumption} {value : a.says.Model} {signs library allocates threadKept : Bool} {args : List Nat} {result : Option Nat} {outside : Outside} {base : BitVec 64} {own : Own} (v d : State)
    (gives : (a.contract value ⟨signs, .float args result, library, outside, allocates, [], threadKept⟩ base own h).Gives v d) (on : Simd.Enabled v) (fp : v.regs.FPCR = 0#64) : Simd.Enabled d ∧ d.regs.FPCR = 0#64 := by
  cases threadKept with
  | false => exact ⟨gives.2.2.1 on, gives.2.2.2 fp⟩
  | true => exact ⟨gives.2.2.1.1 on, gives.2.2.1.2 fp⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
