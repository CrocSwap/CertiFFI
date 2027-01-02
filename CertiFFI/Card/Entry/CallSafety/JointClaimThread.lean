/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.ThreadSteps
/-! Rules for a function that reads the thread register (`mrs xN, tpidr_el0`), for a statement with a variable of the thread (`.thread d`).
`RestThread` is `Rest` with one fact more about the state in which the rest begins: the thread register still holds what it held at the start, and programs may still read it.
  `RestThread.ends`, `RestThread.ends_exit`  the beginning
  `RestThread.own`    own instructions, a `pathK.body` of the tool. Every certified run keeps the thread register, so nothing is to be shown
  `RestThread.mrs`    the instruction itself. Behind it the register holds the value of TPIDR_EL0 at the start
  `RestThread.call`   over a BL to an assumed function, for a header with `threadKept`
  `RestThread.last`   behind the last `mrs` the other rules go on, with `Rest`
Example: Tests/JointClaim/ThreadEnter. -/

noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rLocs_sub rebuildLocs tc_sub)
open IsaWitness.Forms.System.Missing11
open ArmFull
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Behind)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- `Rest`, and at this place the thread register is as at the start. -/
def RestThread (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (fars : List Far) (Done : History → State → Prop) (s : State) (h : History) (pc : BitVec 64) (out : StateSnap) (lands : List (BitVec 64) := []) : Prop :=
  ∀ u, ThreadSame s u → Sofar fars E s h u → At E pc u → atSnap s out u → Sure false plan (fun _ => E) (fun _ => scope) fars lands s.regs.SP_EL0 Done h u

/-- Behind the last `mrs`. -/
theorem RestThread.last (rest : Rest plan E scope fars Done s h pc out lands) : RestThread plan E scope fars Done s h pc out lands := fun u _ => rest u

theorem RestThread.step {next : BitVec 64} {after : StateSnap} {n : Nat}
    (path : RecordedContractN plan E scope n pc next (fun u => atSnap s out u ∧ ThreadSame s u) (fun v => atSnap s after v ∧ ThreadSame s v))
    (rest : RestThread plan E scope fars Done s h next after lands) : RestThread plan E scope fars Done s h pc out lands := by
  intro u same sofar here snap
  obtain ⟨v, moved, there, ⟨snap', same'⟩, log⟩ := path u here ⟨snap, same⟩
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩ (rest v same' ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet moved), low_trans sofar.floats (low_run moved)⟩ there snap')

theorem RestThread.own {next : BitVec 64} {after : StateSnap} {n : Nat} (path : RecordedContractN plan E scope n pc next (atSnap s out) (atSnap s after))
    (rest : RestThread plan E scope fars Done s h next after lands) : RestThread plan E scope fars Done s h pc out lands := .step path.thread rest

/-- Over the read of the thread register, a `singleK.step` of the tool. -/
theorem RestThread.read {next : BitVec 64} {after : StateSnap}
    (path : ThreadContract plan E pc next (fun u => atSnap s out u ∧ ThreadSame s u) (fun v => atSnap s after v ∧ ThreadSame s v))
    (rest : RestThread plan E scope fars Done s h next after lands) : RestThread plan E scope fars Done s h pc out lands := by
  intro u same sofar here snap
  obtain ⟨v, moved, there, ⟨snap', same'⟩, reads⟩ := path u here ⟨snap, same⟩
  exact .own (n := 1) (t := v) ⟨moved, .inr ⟨rfl, reads⟩⟩ (rest v same' ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet moved), low_trans sofar.floats (low_run moved)⟩ there snap')

theorem RestThread.mrs {next : BitVec 64} (rt : BitVec 5) (site : ThreadSite plan E pc next rt) (dst : rt.toNat < 31) (free : Step.FgtTpidrOff (seeReset s).regs)
    (rest : RestThread plan E scope fars Done s h next ⟨out.g.setIfInBounds rt.toNat (ArmFull.Register.TPIDR_EL0.get s.regs), out.sp, out.fl, out.V⟩ lands) : RestThread plan E scope fars Done s h pc out lands :=
  .read (stepThread rt site dst free) rest

/-- Over a BL, as `Rest.call`. `kept`: the description of the called function says that it keeps the thread register (`threadKept` in the header). -/
theorem RestThread.call {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (site : CallSite plan E fars s k pc target room out) (owes : ∀ v, PathCall.Entry E target pc s out v → c.Owes room E v) (kept : ∀ v d, c.Gives v d → ThreadSame v d)
    (rest : ∀ v d w, PathCall.Entry E target pc s out v → c.Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room out (c.Changes v) w →
      RestThread plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) : RestThread plan E scope fars Done s h pc out lands := by
  intro u same sofar here snap
  exact Rest.callAt good det assume site owes sofar here snap fun v d w entry go gives eq mem behind sofar' at' snap' =>
    rest v d w entry gives eq mem behind d (same.trans ((ThreadSame.run go).trans (kept v d gives))) sofar' at' snap'

/-- The beginning with assumed functions, as `Rest.ends`. -/
theorem RestThread.ends {all : List Area} {exits : Bool} {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → RestThread plan E (InAreas all) (far :: more) (Good true) s [] pc out lands)
    (noHeap : (far :: more).any (·.outside.allocates) = false := by rfl) :
    Ends false (far :: more) exits lands none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases exits <;> cases lands <;> exact fun _ low link => (rest low link s (.refl s) ⟨noHeap, .start, fun _ _ _ => rfl⟩ here snap).mono fun _ _ d => ⟨nofun, d⟩

/-- The beginning with exits or traps, or with no assumed function at all, as `Rest.ends_exit`. -/
theorem RestThread.ends_exit {all : List Area} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → RestThread plan E (InAreas all) fars (Good true) s [] pc out lands)
    (noHeap : fars.any (·.outside.allocates) = false := by rfl) :
    Ends false fars true lands none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases fars <;> cases lands <;> exact fun _ low link => (rest low link s (.refl s) ⟨noHeap, .start, fun _ _ _ => rfl⟩ here snap).mono fun _ _ d => ⟨nofun, d⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
