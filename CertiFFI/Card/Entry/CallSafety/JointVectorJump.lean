/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimVector
import CertiFFI.Card.Entry.CallSafety.JointClaimJump
import CertiFFI.Card.Entry.CallSafety.ThroughRules
/-! Rules for a function that works with vector registers and goes to a function behind a pointer: `RestFp.blr`, a call (BLR), and `RestFp.jump`, the end by a jump (BR). Both only for a quiet
function, which makes no system call. As in JointClaimVector.lean the lower halves of v8 to v15 are kept, and FPCR = 0 holds again afterwards if the contract says so (`still`).
`firstHome` serves for refuting a claim: `Sure` leads to the FIRST return of our function. Two claims about one call therefore speak of one state, by `Library.first_unique`. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Behind)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far}
  {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State}
  {h : History} {pc : BitVec 64} {x : Simd.Snap}

/-- A branch through a register leaves the vector instructions switched on. -/
theorem branch_enabled {u v : State} {op : Listing.Op} (det : CodeDet E.code)
    (code : E.code pc op.encode) (ok : SimdRecord.keepsVectors op = true)
    (here : At E pc u) (moved : Run (Through.anyBranch E) 1 u v)
    (on : Simd.Enabled u) : Simd.Enabled v := by
  obtain ⟨_, w, mem, cur⟩ := here
  have eq := det pc w _ mem code
  subst w
  obtain ⟨xs, _, _, path, len, _⟩ := moved.path 0 (OSWitness.Standard.v1QuietK 0 0)
  refine SimdRecord.enabledPath (E := E) path ?_ on
  cases xs with
  | nil => cases len
  | cons p tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    subst tail
    cases path with
    | cons pos edge rest =>
      subst u
      intro q mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨op, ok, by rw [cur.ready.atPC]; exact cur⟩

/-- What has to be known at a call through a pointer: which assumed function, that code stands there, and `Through.Site`. -/
structure BlrSite (E : Env) (fars : List Far) (s : State) (k : Nat) (p : Place)
    (pc target : BitVec 64) (rn : BitVec 5) (room : Nat) (out : StateSnap) : Prop where
  far : ∃ f, fars[k]? = some f ∧ f.outside = .quiet ∧ f.entry = .behind p ∧ f.target = target ∧ pc ∈ f.places .call
  there : ∃ w, E.code target w
  site : Through.Site E [target] s pc target rn room out

variable {k room : Nat} {p : Place} {target : BitVec 64} {rn : BitVec 5}
  {c : Library.Contract} {signs : Bool} {own : Own}

/-- Over a call through a pointer. `assume` is the assumption about the function, `owes` what we supply, `rest` how it goes on behind the call, for every answer that the contract allows. -/
theorem RestFp.blr (good : E.Safe) (det : CodeDet E.code)
    (assume : ∀ v, Comes .quiet fars own E s (.behind p) .call pc target h v → Owed E s (.behind p) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (site : BlrSite E fars s k p pc target rn room x.core)
    (ok : SimdRecord.keepsVectors (.blr ⟨rn⟩) = true)
    (owes : ∀ v, Through.Came E target pc s x.core v → IsaWitness.Std.Simd.bank v = x.v → v.regs.FPCR = 0#64 → c.Owes room E v)
    (still : ∀ v d, c.Gives v d → Simd.Enabled v → v.regs.FPCR = 0#64 → Simd.Enabled d ∧ d.regs.FPCR = 0#64)
    (rest : ∀ v d (w : StateSnap), Through.Came E target pc s x.core v → IsaWitness.Std.Simd.bank v = x.v → c.Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room x.core (c.Changes v) w →
      Simd.Frame x.v (IsaWitness.Std.Simd.bank d) → RestFp plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) ⟨w, IsaWitness.Std.Simd.bank d⟩ lands) : RestFp plan E scope fars Done s h pc x lands := by
  intro u ⟨noHeap, passed⟩ here full
  obtain ⟨f, some, quiet, name, aim, place⟩ := site.far
  have row := site.site
  obtain ⟨v, calls, walk, regs, height, mem⟩ := Through.stepBlr good det row.code site.there row.hrn row.reg here full.1.1
  have entry : Through.Came E target pc s x.core v := ⟨calls.there, walk, regs, height, mem⟩
  have bank : IsaWitness.Std.Simd.bank v = x.v := (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext calls.step.vec).trans full.1.2.1
  have enabled := branch_enabled (op := .blr ⟨rn⟩) det row.code ok here calls.step full.1.2.2
  have fp : v.regs.FPCR = 0#64 := calls.step.extra.1.trans full.2
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [calls.link, here.1]
  have behaves := assume v ⟨u, passed, here, calls, walk⟩
    ⟨calls.there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact row.resume, by rw [height]; exact row.stack.carry walk, by rw [height]; exact row.level⟩ (owes v entry bank fp)
  have below : v.regs.SP_EL0.toNat < s.regs.SP_EL0.toNat := by rw [height]; exact row.below
  have goes : Goes E f.entry false f.target u v := by rw [name, aim]; exact calls
  refine .far (how := .call) some (by decide) (by rw [here.1]; exact place) goes (fun no => by rw [name] at no; cases no) below (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d record came
  obtain rfl : record = Dealt.none := came.2
  obtain ⟨back, _⟩ : Library.Back c E room v d ∧ (signs = true → Pac.SameKey v d) := behaves.2 d .none came
  obtain ⟨on, zero⟩ := still v d back.gives enabled fp
  classical
  let w : StateSnap := ⟨d.regs.gpr, x.core.sp, none, fun q => if Untagged q then memory d q else x.core.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  refine rest v d w entry bank back.gives rfl plain ⟨rfl, ?_, ?_⟩ (bank ▸ frame_of_low back.float) d
    ⟨noHeap, passed.back (how := .call) some (by decide) (by rw [here.1]; exact place) goes (by rw [quiet]; exact came)⟩ (link ▸ back.ready)
    ⟨⟨⟨walk.trans back.walk, rfl, back.sp.trans height, trivial, fun q h => (plain q h).symm⟩, rfl, on⟩, zero⟩
  · exact fun j hj ge ne => (back.saved j hj ge ne).trans (entry.reg j hj ne)
  · intro q no far
    by_cases h : Untagged q
    · refine (plain q h).trans ((back.same q h no ?_).trans (mem q h))
      unfold Library.Stack
      rw [height]
      exact far
    · exact ite_eq_right h

/-- x19 to x29 are as at our entry. -/
def SavedGpr (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 19 ≤ j → j ≠ 30 → g[j] = s.regs.gpr[j]

/-- The end by a jump through a pointer. The return of the other function is ours, so `post` has to show what our claim says there. -/
theorem RestFp.jump (good : E.Safe) (det : CodeDet E.code)
    (link : s.regs.gpr[30] = E.ret)
    (assume : ∀ v, Comes .quiet fars own E s (.behind p) .last pc target h v → Owed E s (.behind p) .last target room v → c.Owes room E v → Behaves .quiet signs .last c E room v own h)
    (site : JumpSite E fars s k p pc target rn room x.core)
    (ok : SimdRecord.keepsVectors (.br ⟨rn⟩) = true)
    (saved : SavedGpr s x.core.g) (frame : Simd.Frame (IsaWitness.Std.Simd.bank s) x.v)
    (owes : ∀ v, Handed s x.core v → IsaWitness.Std.Simd.bank v = x.v → v.regs.FPCR = 0#64 → c.Owes room E v)
    (still : ∀ v d, c.Gives v d → Simd.Enabled v → v.regs.FPCR = 0#64 → Simd.Enabled d ∧ d.regs.FPCR = 0#64)
    (post : ∀ v t, Handed s x.core v → IsaWitness.Std.Simd.bank v = x.v → Through.BackHome c E room v t → t.regs._PC = E.ret → t.regs.SP_EL0 = s.regs.SP_EL0 → SavedGpr s t.regs.gpr → LowFloats s t → Simd.Enabled t → t.regs.FPCR = 0#64 → Done (⟨k, v, t, .none⟩ :: h) t) :
    RestFp plan E scope fars Done s h pc x lands := by
  intro u ⟨_, passed⟩ here full
  obtain ⟨f, some, quiet, name, aim, place⟩ := site.far
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBr good det site.code site.there site.register site.holds here full.1.1
  have handed : Handed s x.core v := ⟨walk, regs, height, mem⟩
  have bank : IsaWitness.Std.Simd.bank v = x.v := (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext jumps.step.vec).trans full.1.2.1
  have enabled := branch_enabled (op := .br ⟨rn⟩) det site.code ok here jumps.step full.1.2.2
  have fp : v.regs.FPCR = 0#64 := jumps.step.extra.1.trans full.2
  have home : v.regs.gpr[30] = E.ret := by rw [regs, site.lr, link]
  have top : v.regs.SP_EL0 = s.regs.SP_EL0 := height.trans site.sp
  have behaves := assume v ⟨u, passed, here, jumps, walk⟩
    ⟨jumps.there, ⟨home, top⟩, by rw [height]; exact site.stack.carry walk, by rw [height]; exact site.level⟩ (owes v handed bank fp)
  refine .last some (by rw [here.1]; exact place) (by rw [name, aim]; exact jumps) (fun no => by rw [name] at no; cases no) top home (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d record came
  obtain rfl : record = Dealt.none := came.2
  have back : Through.BackHome c E room v d := behaves.2 d .none came
  obtain ⟨on, zero⟩ := still v d back.gives enabled fp
  have before : LowFloats s v := low_of_frame (by rw [bank]; exact frame)
  refine post v d handed bank back (came.1.1.1.trans home) (came.1.1.2.trans top) ?_ (low_trans before back.float) on zero
  intro j hj ge ne
  exact (back.saved j hj ge ne).trans (by rw [regs]; exact saved j hj ge ne)

/-- One step that is a RET is the whole way of a called function that consists of a RET alone. -/
theorem retWay {v t : State} (moved : Run E 1 v t) (ne : v.regs._PC ≠ v.regs.gpr[30]) :
    Library.Way (Library.Until E v) 1 v t := by
  intro main k
  obtain ⟨xs, ks, os, path, len, _⟩ := moved.path main k
  refine ⟨xs,ks,os,path,len,?_⟩
  cases xs with
  | nil => cases len
  | cons p tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    subst tail
    cases path with
    | cons pos edge rest =>
      subst v
      intro st h
      obtain rfl := List.mem_singleton.mp h
      exact fun bad => bad.elim (fun h => ne h.1) (fun h => Nat.lt_irrefl _ h.1)

/-- With one called function, quiet and never reached by a last jump, `Sure` leads by user instructions alone to an end that is the FIRST return of our function, if each end is a return. -/
theorem firstHome {plan : AccessPlan} {E : Env} (good : E.Safe) {scope : BitVec 64 → Prop} {f : Far} (quiet : f.outside = .quiet)
    (noLast : f.places .last = []) {Done : History → State → Prop} {x : State} {h : History} {s : State}
    (sure : Sure true plan (fun _ => E) (fun _ => scope) [f] [] x.regs.SP_EL0 Done h s) (stays : f.mayEnd = false := by rfl) :
    ∃ h' t n, Library.Way (Library.Home E x) n s t ∧ Done h' t := by
  induction sure with
  | done d => exact ⟨_, _, 0, fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩, d⟩
  | own r _ ih =>
    obtain ⟨h', t, n, w, d⟩ := ih
    have log : SimdRecord.Log _ _ _ _ _ _ := r
    exact ⟨h', t, _, Library.Way.append (fun main l => by
      obtain ⟨xs, ks, os, p, len, each⟩ := log.run.path main l
      exact ⟨xs, ks, os, p, len, fun st mem d => (each st mem).1 d.1⟩) w, d⟩
  | land l _ _ => obtain ⟨_, mem, _⟩ := l.there; cases mem
  | @far h k f' how s v at_ ne _ goes _ below some _ ih =>
    have e : f' = f := by
      cases k with
      | zero => exact (Option.some.inj at_).symm
      | succ k => cases at_
    subst e
    obtain ⟨t, record, back⟩ := some
    obtain ⟨h', u, n, w, d⟩ := ih t record back
    have first : Library.Way (Library.Home E x) 1 s v := by
      have step : ∃ F : Env, F.ret = E.ret ∧ Run F 1 s v := by
        revert goes
        cases f'.entry <;> cases how.jump <;> intro goes
        · exact ⟨E, rfl, goes.step⟩
        · exact ⟨E, rfl, goes.1⟩
        · exact ⟨Through.anyBranch E, rfl, goes.step⟩
        · exact ⟨Through.anyBranch E, rfl, goes.step⟩
        · exact ⟨Through.anyBranch E, rfl, goes.step⟩
        · exact ⟨Through.anyBranch E, rfl, goes.step⟩
      obtain ⟨F, same, step⟩ := step
      intro main l
      obtain ⟨xs, ks, os, p, len, each⟩ := step.path main l
      exact ⟨xs, ks, os, p, len, fun st mem d => (each st mem).1 (d.1.trans same.symm)⟩
    rw [quiet] at back
    obtain ⟨⟨_, m, way⟩, _⟩ := back
    exact ⟨h', u, _, Library.Way.append (Library.Way.append first (Library.way_home good below way)) w, d⟩
  | @last h k f' s v at_ mem _ _ _ _ _ _ =>
    have e : f' = f := by
      cases k with
      | zero => exact (Option.some.inj at_).symm
      | succ k => cases at_
    subst e
    rw [noLast] at mem
    cases mem
  | @farEnd h k f' how s v at_ ends _ _ _ _ _ _ _ | @lastEnd h k f' s v at_ ends _ _ _ _ _ _ =>
    have e : f' = f := by
      cases k with
      | zero => exact (Option.some.inj at_).symm
      | succ k => cases at_
    subst e
    rw [stays] at ends
    cases ends

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
