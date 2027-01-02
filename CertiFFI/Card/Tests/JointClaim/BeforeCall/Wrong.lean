/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.MayEnd
import CertiFFI.Card.Tests.JointClaim.BeforeCall.SpinsPaths
import CertiFFI.Card.Tests.JointClaim.BeforeCall.WritesPaths
import CertiFFI.Card.Entry.CallSafety.LibraryOwn
/-! WRONG CASES for an assumed function that may end the program (`mayEnd`), on the two functions of before_call.c. Both do their wrong thing before they call `xmalloc`: `spins` runs for ever, `writes_first` writes to the address in x0.
The word on `xmalloc` excuses neither. If only one call meets the premises, the joint claim is FALSE for them: with every model, every condition, every stack and every number of steps. `MayEnd.stuck` with its premises filled. -/
noncomputable section
namespace CertiFFI.Card.Tests.BeforeCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Interrupt
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000

/-- As in the handbook's example `node_must`; `at_` is the place of the only call. -/
def xmalloc (at_ : Nat) : Assumption := { entry := .at_ 0x100000b0, room := 4672, calls := [at_], outside := .system (.gives (.reg 0) (.every 16)), says := .library (.allocator (.gives (.reg 0) (.every 16)) false true) }
def header (code : Code) (at_ : Nat) : Header := { code := fun _ => code, assumed := [xmalloc at_], free18 := true, kept := 18, answer := .bits 0 0 64 }

/-- A run of our own steps and a second one of the same length, from one state, end in one state. -/
theorem same_run {plan : AccessPlan} {E : Env} {P Q : BitVec 64 → Prop} {n : Nat} {s t u : State} (a : Recorded plan E P n s t) (b : Recorded plan E Q n s u) : t = u := by
  obtain ⟨xs, _, _, p, hx, _⟩ := a.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨ys, _, _, q, hy, _⟩ := b.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  exact Claim.Library.Own.same_end p q (hx.trans hy.symm)
theorem no_step {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {s t : State} (a : Recorded plan E P 0 s t) : t = s := by
  obtain ⟨xs, _, _, p, hx, _⟩ := a.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  cases p with
  | nil => rfl
  | cons _ _ _ => simp at hx

/-- One call that meets everything that the claim asks of the caller. `more`: what else is known of it. -/
def OneCall (H : Header) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (more : AccessPlan → Env → State → Own → Hidden H.guard → H.Held → Prop) : Prop :=
  ∃ plan E s own hid m, Claim.Loaded plan E (H.code 0 :: H.reaches 0) ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc (H.code 0).pc (H.code 0).text 0) s ∧ E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧
    H.Premises models 0 allowed stack plan E s own hid m (H.handed []) ∧ more plan E s own hid m

/-- Our first instruction is no place of a call, and the function is not at its end there. -/
theorem first_is_no_call {code : Code} {at_ : Nat} {own : Own} {s v : State} {pc : BitVec 64} (here : v.regs._PC = pc) (ne : pc ≠ 0 + BitVec.ofNat 64 at_) (k : Nat) (f : Far) (how : How)
    (hit : ((header code at_).fars 0 own s)[k]? = some f) : v.regs._PC ∉ f.places how := by
  rw [here]
  have hit : [(xmalloc at_).far 0 own s][k]? = some f := hit
  cases k with
  | succ k => simp at hit
  | zero =>
    obtain rfl : (xmalloc at_).far 0 own s = f := by simpa using hit
    cases how <;> simp_all [Assumption.far, Assumption.places, xmalloc]

/-! ## `spins` -/
namespace Spins
open CertiFFI.Card.Tests.BeforeCall.SpinsCode
def code : Code := ⟨image.spinsPC, Steps.spins.listing, Steps.spins.width⟩
abbrev here : BitVec 64 := Steps.spins.site image 0
/-- Every number of steps leads back to the first instruction. -/
theorem round {plan : AccessPlan} {E : Env} (l : Steps.spins.Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (P : BitVec 64 → Prop) :
    ∀ (n : Nat) (s : State), At E here s → ∃ t, Recorded plan E P (n + 1) s t ∧ At E here t
  | 0, s, at_ => by
    obtain ⟨t, _, there, _, log⟩ := Steps.spins.path0.body (img := image) l good det s P (initial s) (by rfl) s at_ (startSnap s)
    exact ⟨t, log, there⟩
  | n + 1, s, at_ => by
    obtain ⟨t, log, there⟩ := round l good det P n s at_
    obtain ⟨u, _, again, _, log'⟩ := Steps.spins.path0.body (img := image) l good det t P (initial t) (by rfl) t there (startSnap t)
    exact ⟨u, log.append log', again⟩
/-- `spins` has no certificate. -/
theorem refused {models : Models (header code 0x100000c8).assumed} {allowed : (header code 0x100000c8).Seen → (header code 0x100000c8).Held → Prop} {stack : (header code 0x100000c8).Seen → (header code 0x100000c8).Held → Nat}
    {steps : Option ((header code 0x100000c8).Seen → (header code 0x100000c8).Held → Nat)} {value : (header code 0x100000c8).Seen → (header code 0x100000c8).Held → End (header code 0x100000c8) → Prop}
    (one : OneCall (header code 0x100000c8) models allowed stack fun _ _ _ _ _ _ => True) : ¬ WorksJoint (header code 0x100000c8) models 0 allowed stack steps value := by
  intro works
  obtain ⟨plan, E, s, own, hid, m, loaded, good, det, start, low, link, prem, _⟩ := one
  have l : Steps.spins.Loaded image plan E := loaded
  have ends := works.2 plan E s loaded good det start own hid m prem
  cases steps with
  | some n => exact ends
  | none =>
    refine CertiFFI.Card.Tests.JointClaim.MayEnd.stuck (P := fun _ t => At E here t) ?_ ?_ ?_ (ends nofun low link) start
    · intro h n a b at_ ran
      cases n with
      | zero => exact no_step (ran.2.resolve_right fun h => absurd h.1 (by decide)) ▸ at_
      | succ n =>
        obtain ⟨t, log, there⟩ := round l good det (fun _ => True) n a at_
        rcases ran.2 with own | ⟨_, op, reads, row, _⟩
        · exact same_run own log ▸ there
        · -- The one read of the thread register isn't what stands here.
          rw [(congrArg plan at_.1).trans (l.planAt 0 (by decide))] at row
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj row)
          exact reads.elim
    · rintro h t ⟨pc, w, word, _⟩ ⟨_, _, e, _, arrives, holds⟩
      match e, arrives rfl, holds with
      | .returns .., a, _ => exact good.miss _ _ word (pc.symm.trans a.1)
      | .leaves i .., _, _ => exact i.elim0
    · exact fun h t at_ k f how hit => first_is_no_call at_.1 (by decide +kernel) k f how hit
end Spins

/-! ## `writes_first` -/
namespace Writes
open CertiFFI.Card.Tests.BeforeCall.WritesCode
def code : Code := ⟨image.writes_firstPC, Steps.writes_first.listing, Steps.writes_first.width⟩
abbrev here : BitVec 64 := Steps.writes_first.site image 0
/-- A run with a step in it begins with the store, so the byte at x0 is one that the statement lets us touch. -/
theorem touches {plan : AccessPlan} {E : Env} (l : Steps.writes_first.Loaded image plan E) {P : BitVec 64 → Prop} {n : Nat} {s t : State} (at_ : At E here s) (ran : Recorded plan E P (n + 1) s t) : P (arg 64 s 0) := by
  obtain ⟨xs, _, _, p, hx, all⟩ := ran.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  cases p with
  | nil => simp at hx
  | cons pre e tail =>
    obtain ⟨_, _, op, align, planned, ret⟩ := all _ List.mem_cons_self
    have row := l.planAt 0 (by decide)
    rw [show Layout.pc image.writes_firstPC Steps.writes_first.listing 0 = here from rfl, ← at_.1] at row
    subst pre
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans row))
    have access := ret.access
    have byte := access.span.covers 0 (by decide)
    have place : (LoadStore.StrImmU.offset (⟨1, 0, 0, 31⟩ : LoadStore.StrImmU.Fields) : BitVec 64) = 0#64 := by decide +kernel
    have there : ∀ x : State, (⟨0#5, LoadStore.StrImmU.offset ⟨1, 0, 0, 31⟩, 8, true, none⟩ : Access).addr x + BitVec.ofNat 64 0 = arg 64 x 0 := fun x => by
      rw [place, BitVec.add_zero]
      show x.regs.gpr[0] + 0#64 = _
      rw [BitVec.add_zero]
      simp [arg, reg]
    exact (there _) ▸ byte
/-- `writes_first` has no certificate, if in one call x0 points to a byte that the statement doesn't name. -/
theorem refused {models : Models (header code 0x100000e0).assumed} {allowed : (header code 0x100000e0).Seen → (header code 0x100000e0).Held → Prop} {stack : (header code 0x100000e0).Seen → (header code 0x100000e0).Held → Nat}
    {steps : Option ((header code 0x100000e0).Seen → (header code 0x100000e0).Held → Nat)} {value : (header code 0x100000e0).Seen → (header code 0x100000e0).Held → End (header code 0x100000e0) → Prop}
    (one : OneCall (header code 0x100000e0) models allowed stack fun _ _ s own hid m =>
      ¬ (header code 0x100000e0).scope ((header code 0x100000e0).allAreas 0 s hid (stack ((header code 0x100000e0).seen s) m) m ++ (header code 0x100000e0).errnoArea own) [] [] (arg 64 s 0)) :
    ¬ WorksJoint (header code 0x100000e0) models 0 allowed stack steps value := by
  intro works
  obtain ⟨plan, E, s, own, hid, m, loaded, good, det, start, low, link, prem, away⟩ := one
  have l : Steps.writes_first.Loaded image plan E := loaded
  have ends := works.2 plan E s loaded good det start own hid m prem
  cases steps with
  | some n => exact ends
  | none =>
    refine CertiFFI.Card.Tests.JointClaim.MayEnd.stuck (P := fun h t => h = [] ∧ t = s) ?_ ?_ ?_ (ends nofun low link) ⟨rfl, rfl⟩
    · rintro h n a b ⟨rfl, rfl⟩ ran
      cases n with
      | zero => exact ⟨rfl, no_step (ran.2.resolve_right fun h => absurd h.1 (by decide))⟩
      | succ n =>
        rcases ran.2 with own' | ⟨_, op, reads, row, _⟩
        · exact absurd (touches l start own') away
        · rw [(congrArg plan start.1).trans (l.planAt 0 (by decide))] at row
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj row)
          exact reads.elim
    · rintro h t ⟨rfl, rfl⟩ ⟨_, _, e, _, arrives, holds⟩
      obtain ⟨pc, w, word, _⟩ := start
      match e, arrives rfl, holds with
      | .returns .., a, _ => exact good.miss _ _ word (pc.symm.trans a.1)
      | .leaves i .., _, _ => exact i.elim0
    · rintro h t ⟨rfl, rfl⟩ k f how hit
      exact first_is_no_call start.1 (by decide +kernel) k f how hit
end Writes

#print axioms Spins.refused
#print axioms Writes.refused
end CertiFFI.Card.Tests.BeforeCall
end
