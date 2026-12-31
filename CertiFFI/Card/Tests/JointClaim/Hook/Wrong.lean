/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Hook.Example

/-! Two unsound headers and a false return value for the sound header. -/
noncomputable section
namespace CertiFFI.Card.Tests.Hook.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem written : ({ header with vars := [{ hook with written := true }] } : Header).sound 528 = false := by
  decide +kernel

theorem misplaced :
    ({ header with assumed := [{ callback with entry := .behindVar 0x20004 }] } : Header).sound 528 = false := by
  decide +kernel

def missingOne (f : Choice) (x : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  e = .returns ⟨f ((x.x 0).extractLsb' 0 32), (), left, []⟩

/-- Scalar version of Joint.firstHome. Each certificate reaches a first
return, so we can compare the two answers in the same state. -/
theorem scalarFirstHome {plan : AccessPlan} {E : Env} (good : E.Safe) {scope : BitVec 64 → Prop} {f : Far} (quiet : f.outside = .quiet)
    (noLast : f.places .last = []) {Done : History → State → Prop} {x : State} {h : History} {s : State}
    (sure : Sure false plan (fun _ => E) (fun _ => scope) [f] [] x.regs.SP_EL0 Done h s) (stays : f.mayEnd = false := by rfl) :
    ∃ h' t n, Library.Way (Library.Home E x) n s t ∧ Done h' t := by
  induction sure with
  | done d => exact ⟨_, _, 0, fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩, d⟩
  | own r _ ih =>
    obtain ⟨h', t, n, w, d⟩ := ih
    exact ⟨h', t, _, Library.Way.append (fun main l => by
      obtain ⟨xs, ks, os, p, len, each⟩ := r.1.path main l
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

open Example

theorem ending {v : header.Seen → header.Held → End header → Prop} {z : BitVec 32}
    (w : WorksJoint header (models id) base allowed (fun _ _ => 528) none v)
    (is : ∀ replies e, v (header.seen first replies) held e → e = .returns ⟨z, (), left, []⟩) :
    ∃ t n, Library.Way (Library.Home machine first) n first t ∧ Library.Home machine first t ∧
      reg 32 t.regs.gpr 0 = z := by
  have r := w.2 (accessPlan base) machine first loaded_ safe (Platform.Linked.det checked) entered begin_ () held
    ⟨nofun, ⟨ptr, trivial⟩, nofun,
      ⟨nofun, nofun, trivial, trivial, fun _ mem => .inl (by rw [List.mem_singleton.mp mem]),
        trivial, trivial, trivial, ⟨given, trivial⟩, trivial, trivial, trivial⟩,
      (by decide : 0x80030000#64 ≠ 0#64), fun _ => stack, sep,
      fun _ => ⟨fun _ => steady, starts⟩, fun _ => away, nofun, nofun⟩
  have sure := r nofun (by decide) link
  obtain ⟨h, t, n, way, _, _, e, model, arrives, holds⟩ :=
    scalarFirstHome (f := callback.far base begin_ first) (scope := InAreas (areas base first))
      safe rfl rfl sure
  obtain rfl := is _ _ model
  obtain ⟨g, V, _, ⟨_, regs, sp, _⟩, _, _, answer, _⟩ := holds
  exact ⟨t, n, way, ⟨(arrives rfl).1, sp⟩, by rw [regs]; exact answer⟩

/-- For the concrete call the first return has w0 = 8. -/
theorem eight : ∃ t n, Library.Way (Library.Home machine first) n first t ∧ Library.Home machine first t ∧
    reg 32 t.regs.gpr 0 = 8#32 :=
  ending (works id base (by decide) (by decide)) (fun _ _ h => h)

theorem not_missingOne : ¬ WorksJoint header (models id) base allowed (fun _ _ => 528) none (missingOne id) := by
  intro wrong
  obtain ⟨t, _, a, ta, right⟩ := eight
  obtain ⟨u, _, b, ub, bad⟩ := ending (z := 7#32) wrong (fun _ _ h => h)
  obtain ⟨_, _, _, p, _, np⟩ := a 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_, _, _, q, _, nq⟩ := b 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain rfl := (Library.first_unique (D := Library.Home machine first) p q np nq ta ub).1
  exact absurd (right.symm.trans bad) (by decide)

theorem wrong_value : ¬ CertifiedJoint header (Choice := Choice) .anywhere .back models [] []
    allowed (fun _ _ => 528) 528 none missingOne :=
  fun claim => not_missingOne (claim.works id base (by decide) (by decide))

end CertiFFI.Card.Tests.Hook.Wrong
end
