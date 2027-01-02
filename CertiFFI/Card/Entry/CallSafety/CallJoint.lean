/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointPathAfter
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts

/-! Call a function that has a proved joint claim (`WorksJoint`) and assumes nothing itself: BL, called function, RET.

THE CLAIM OF THE CALLED FUNCTION IS A HYPOTHESIS here. If its model allows no end for some call, the hypothesis is false and everything follows from it. So the certificate of a caller counts only together with the proof
of exactly this claim for exactly these bytes, not of a similar one.

The model is a relation: the caller gets SOME end that it allows, doesn't learn which one it will be, and has to go on from each.
`own` is chosen by the caller, for the claim holds for every one; here only its `errno` address matters. With `H.errno` the premises ask `own.Steady`. A caller that itself calls malloc has no steady one: it takes another one for
this call, constant, with the same `errno` address and `whole = bytes []`.
TWO THINGS stand only in the `Run` and the `Recorded` and in no sentence of `LeftJoint`: d8 to d15 are as before (`low_run`), and the signing key is still there (`callJointKeepKey`).
NOT COVERED (`Alone`): a called function that calls an unknown one, leaves at an exit, lands through a register, works with vector registers, or reads the thread register. So also none with a stack guard, for `__stack_chk_fail` stands there as an exit or as an
assumed function. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Release.Export.KitMem (Untagged)
open CertiFFI.Card.Entry.CallSafety.Claim (only_loaded only_safe only_det only_at)
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (Header End Own Hidden Models WorksJoint)
set_option autoImplicit false

/-- The function assumes no other function, leaves nowhere, lands nowhere through a register, and works without vector registers, and it does not read the thread register (both stand in `vectors`). -/
structure Alone (H : Header) : Prop where
  assumed : H.assumed = []
  exits : H.exits = []
  lands : H.lands = []
  vectors : (H.vectors.any || H.threads) = false

theorem Alone.noVectors {H : Header} (alone : Alone H) : H.vectors.any = false := (Bool.or_eq_false_iff.mp alone.vectors).1
theorem Alone.noThread {H : Header} (alone : Alone H) : H.threads = false := (Bool.or_eq_false_iff.mp alone.vectors).2

/-- What the caller learns at the place behind the call: an end that the model allows, and what the claim says about it. `v` is the state at the first instruction of the called function. -/
def Learned (H : Header) (at_ : BitVec 64) (stack : H.Seen → H.Held → Nat) (value : H.Seen → H.Held → End H → Prop) (own : Own) (h : Hidden H.guard) (m : H.Held) (v d : State) : Prop :=
  let n := stack (H.seen v) m
  ∃ e, value (H.seen v (H.replies own [])) m e ∧ H.Holds at_ v own m n (H.allAreas at_ v h n m ++ H.errnoArea own) [] [] d e

/-- BL, callee, RET, for a callee with a joint claim that names no number of instructions. `at_` is its load address. -/
theorem callJointSome {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {base at_ : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k : Nat} {s u : State} {out : StateSnap}
    {H : Header} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {value : H.Seen → H.Held → End H → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E (H.code at_ :: H.reaches at_)) (live : 0 < (H.code at_).text.count)
    (ok : Layout.callOK base t i ((H.code at_).pc + (H.code at_).text.entry) = true)
    (back : ∀ c ∈ H.code at_ :: H.reaches at_, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (alone : Alone H) (cert : WorksJoint H models at_ allowed stack none value)
    (own : Own) (h : Hidden H.guard) (m : H.Held)
    (given : ∀ v, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v →
      H.Premises models at_ allowed stack plan (Claim.only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v own h m [])
    (inside : ∀ v, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v →
      ∀ q, Claim.Memory.InAreas (H.allAreas at_ v h (stack (H.seen v) m) m ++ H.errnoArea own) q → scope q) :
    ∃ v d n, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v ∧
      Learned H at_ stack value own h m v d ∧ Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧ At E (Layout.pc base t i + 4#64) d := by
  obtain ⟨v, d, n, enter, done, body, log, atNext⟩ :=
    callSome caller good det loaded live ok back cursor path snap (scope := scope) (Post := Learned H at_ stack value own h m) (by
      intro v enter low link
      have quiet : H.allocates = false := by simp [Header.allocates, alone.assumed]
      have none' : ∀ bs, H.handed bs = [] := fun bs => by simp [Header.handed, quiet]
      have ends := cert.2 plan (Claim.only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v
        (only_loaded loaded) (only_safe good back) (only_det det) (only_at live enter.regs.cursor) own h m (by rw [none']; exact given v enter)
      simp only [none', Header.fars, quiet, alone.assumed, alone.exits, alone.lands, alone.noVectors, Header.inPieces, alone.noThread, Bool.or_false, List.map_nil, List.isEmpty_nil, Bool.not_true, Option.map_none, Claim.Joint.Ends] at ends
      obtain ⟨n, d, ran, log, atRet, -, e, val, holds⟩ := ends low link
      refine ⟨n, d, ran, log.widen fun q hq => inside v enter q ?_, atRet, e, val, holds.2⟩
      simpa only [Header.scopeAll, Header.scope, show H.lends = false by simp [Header.lends, alone.assumed], quiet] using hq)
  exact ⟨v, d, n, enter, done, body, log, atNext⟩

/-- `callJointSome` for a callee whose claim names the number of its instructions: BL adds one. -/
theorem callJoint {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {base at_ : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k : Nat} {s u : State} {out : StateSnap}
    {H : Header} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack steps : H.Seen → H.Held → Nat} {value : H.Seen → H.Held → End H → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E (H.code at_ :: H.reaches at_)) (live : 0 < (H.code at_).text.count)
    (ok : Layout.callOK base t i ((H.code at_).pc + (H.code at_).text.entry) = true)
    (back : ∀ c ∈ H.code at_ :: H.reaches at_, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (alone : Alone H) (cert : WorksJoint H models at_ allowed stack (some steps) value)
    (own : Own) (h : Hidden H.guard) (m : H.Held)
    (given : ∀ v, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v →
      H.Premises models at_ allowed stack plan (Claim.only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v own h m [])
    (inside : ∀ v, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v →
      ∀ q, Claim.Memory.InAreas (H.allAreas at_ v h (stack (H.seen v) m) m ++ H.errnoArea own) q → scope q) :
    ∃ v d, Entry E (Layout.pc (H.code at_).pc (H.code at_).text 0) (Layout.pc base t i) s out v ∧
      Learned H at_ stack value own h m v d ∧ Run E (steps (H.seen v) m + 1) u d ∧ Recorded plan E scope (steps (H.seen v) m + 1) u d ∧ At E (Layout.pc base t i + 4#64) d := by
  refine call caller good det loaded live ok back cursor path snap (scope := scope) (n := fun v => steps (H.seen v) m) (Post := Learned H at_ stack value own h m) ?_
  intro v enter low link
  have quiet : H.allocates = false := by simp [Header.allocates, alone.assumed]
  have none' : ∀ bs, H.handed bs = [] := fun bs => by simp [Header.handed, quiet]
  have ends := cert.2 plan (Claim.only E (H.code at_ :: H.reaches at_) (Layout.pc base t i + 4#64)) v
    (only_loaded loaded) (only_safe good back) (only_det det) (only_at live enter.regs.cursor) own h m (by rw [none']; exact given v enter)
  simp only [none', Header.fars, quiet, alone.assumed, alone.exits, alone.lands, alone.noVectors, Header.inPieces, alone.noThread, Bool.or_false, List.map_nil, List.isEmpty_nil, Bool.not_true, Option.map_some, Claim.Joint.Ends] at ends
  obtain ⟨d, ran, log, atRet, -, e, val, holds⟩ := ends low link
  refine ⟨d, ran, log.widen fun q hq => inside v enter q ?_, atRet, e, val, holds.2⟩
  simpa only [Header.scopeAll, Header.scope, show H.lends = false by simp [Header.lends, alone.assumed], quiet] using hq

/-- What is left behind the call, in the words of the caller: `out` is its snapshot before the BL, `w` the one behind it. As `Left`, and besides variables, `errno`, arrays of structs and lists. `r`: what the model says. -/
structure LeftJoint (H : Header) (at_ next : BitVec 64) (n : Nat) (own : Own) (h : Hidden H.guard) (m : H.Held) (v : State) (out w : StateSnap)
    (r : Claim.Joint.Gives H.answer H.vectors.result H.blocks H.arrays H.vars H.errno H.structs H.lists) (nodes : List (Option Nat)) (d : State) : Prop where
  sp : w.sp = out.sp
  flags : w.fl = none
  result : H.answer.Holds v w.g r.result (Claim.Memory.lengths H.arrays m.arrays)
  ranges : ∀ b ∈ H.results, b.ok w.g
  points : Claim.Memory.AllPoint v H.lists m.lists w.g H.nodes nodes
  float : Claim.Joint.FloatResult.Holds d _ r.float
  saved : ∀ j (hj : j < 31), H.kept ≤ j → j ≠ 30 → (H.free18 = true → j ≠ 18) → w.g[j] = out.g[j]
  link : w.g[30] = next
  others : ∀ q, (∀ a ∈ H.allAreas at_ v h n m ++ H.errnoArea own, a.written = true → ¬ Claim.bytes a.start a.size q) → w.V q = out.V q
  written : ∃ V : Bytes, (∀ q, Untagged q → w.V q = V q) ∧ r.left.Holds at_ own.errno v V m

/-- The caller's view of the end. -/
theorem Learned.left {E : Env} {target pc at_ : BitVec 64} {s v d : State} {out : StateSnap} {H : Header} {stack : H.Seen → H.Held → Nat} {value : H.Seen → H.Held → End H → Prop}
    {own : Own} {h : Hidden H.guard} {m : H.Held} (alone : Alone H) (saves : H.kept ≤ 30) (enter : Entry E target pc s out v) (done : Learned H at_ stack value own h m v d) :
    ∃ w r nodes, atSnap s w d ∧ value (H.seen v []) m (.returns r nodes []) ∧ LeftJoint H at_ (pc + 4#64) (stack (H.seen v) m) own h m v out w r nodes d := by
  have quiet : H.allocates = false := by simp [Header.allocates, alone.assumed]
  have calm : H.outside = .quiet := Claim.Joint.outside_quiet H alone.assumed
  have nolib : H.library = false := by simp [Header.library, alone.assumed]
  have nojump : H.endsByJump = false := by simp [Header.endsByJump, alone.assumed]
  have noreply : H.replies own [] = [] := by unfold Header.replies; split <;> rfl
  obtain ⟨e, val, holds⟩ := done
  rw [noreply] at val
  cases e with
  | leaves i => exact absurd i.isLt (by simp [alone.exits])
  | asks k => exact holds.elim
  | returns r nodes gone =>
    obtain ⟨g, V, tells, last, saved, points, res, ranges, -, float, others, left⟩ := holds
    simp only [Header.Tells, quiet, Prod.mk.injEq] at tells
    obtain ⟨-, rfl⟩ := tells
    rw [calm] at last others
    rw [nolib] at others
    unfold Header.Keeps at saved
    rw [nojump] at saved
    obtain ⟨w, after, regs, sp, flags, low, high⟩ := seen enter last
    subst regs
    refine ⟨w, r, nodes, after, val, sp, flags, res, ranges, points, float, ?_, ?_, ?_, V, low, left⟩
    · intro j hj le ne free
      refine Eq.trans ?_ (enter.regs.regs j hj ne)
      cases c : H.free18 <;> rw [c] at saved
      · exact saved j hj le
      · exact saved j hj le (free c)
    · refine Eq.trans ?_ enter.regs.link
      cases c : H.free18 <;> rw [c] at saved
      · exact saved 30 (by decide) saves
      · exact saved 30 (by decide) saves (by decide)
    · intro q far
      by_cases plain : Untagged q
      · exact (low q plain).trans ((others q far).trans (enter.memoryAt plain))
      · exact high q plain

end CertiFFI.Card.Entry.CallSafety.PathCall
end
