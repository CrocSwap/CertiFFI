/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! # What the example shows
`check` says: at least one start state meets the conditions. Here that is a theorem: the call of `Example` meets everything that `WorksJoint` asks, at a load address of which the certificate speaks. Only that the assumed functions do what is assumed stays a premise: the example shows it
for functions behind pointers and for none that is named by its place.
Whoever changes `Example`, `Header.Premises` or `Called` later gets an error here if they drift apart. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The assumed functions behave as described in the call that starts in `s`: the one premise that the example doesn't show. -/
def Header.Behave (H : Header) (models : Models H.assumed) (base : BitVec 64) (stack : H.Seen → H.Held → Nat) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held) (handed : List (BitVec 64 × Nat)) : Prop :=
  EachFrom (fun k a value => a.HoldsLent value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s)
    (H.scope (H.allAreas base s h (stack (H.seen s) m) m ++ H.errnoArea own) handed) (H.writes own (H.allAreas base s h (stack (H.seen s) m) m ++ H.errnoArea own) handed) k) 0 H.assumed models

/-- ONE call at a load address of which the claim speaks. With `P` in place of what the claim promises, the conclusion of the certificate can be applied to it as soon as the assumed functions behave. -/
theorem Example.meets {H : Header} {load : Load} {full : Bool} {used : Option Nat} {ends : Option (Fin H.exits.length)} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {maxStack : Nat}
    {value : H.Seen → H.Held → End H → Prop} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} (ex : Example H load full used ends models allowed stack maxStack value handed) :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held),
      load.Placed base ∧ (∀ P : Prop, Called (H.code base) (H.reaches base) plan E s P → P) ∧ E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧ (H.vectors.any = true → Simd.Enabled s) ∧
      (H.Behave models base stack E s own h m (H.handed (handed (H.seen s) m)) → H.Premises models base allowed stack plan E s own h m (H.handed (handed (H.seen s) m))) := by
  obtain ⟨base, plan, E, s, own, h, m, placed, loaded, safe, det, here, low, link, _, signs, vectors, exits, _, _, _, given, may, _, lent, _, apart, _, _, _, starts, away, heap, _, landing, _⟩ := ex
  exact ⟨base, plan, E, s, own, h, m, placed, fun _ called => called loaded safe det here, low, link, vectors, fun behave => ⟨signs, behave, fun e mem => (exits e mem).stands, given, may, lent, apart, starts, fun l => (away l).1, heap, landing⟩⟩

/-- For a program with fixed addresses this call stands at load address 0, where the certificate's `works` speaks. -/
theorem Example.meets_fixed {H : Header} {full : Bool} {used : Option Nat} {ends : Option (Fin H.exits.length)} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {maxStack : Nat}
    {value : H.Seen → H.Held → End H → Prop} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} (ex : Example H .fixed full used ends models allowed stack maxStack value handed) :
    ∃ (plan : AccessPlan) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held),
      (∀ P : Prop, Called (H.code 0) (H.reaches 0) plan E s P → P) ∧ E.ret.toNat < 2^55 ∧ s.regs.gpr[30] = E.ret ∧ (H.vectors.any = true → Simd.Enabled s) ∧
      (H.Behave models 0 stack E s own h m (H.handed (handed (H.seen s) m)) → H.Premises models 0 allowed stack plan E s own h m (H.handed (handed (H.seen s) m))) := by
  obtain ⟨base, plan, E, s, own, h, m, placed, rest⟩ := ex.meets
  obtain rfl := placed.zero
  exact ⟨plan, E, s, own, h, m, rest⟩

/-- The same for the call in which new memory comes, for a function that works with an allocator. -/
theorem Header.Ready.meets {H : Header} {load : Load} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : List (BitVec 64 × Nat)}
    {base : BitVec 64} {plan : AccessPlan} {E : Env} {s : State} {own : Own} {h : Hidden H.guard} {m : H.Held} (r : H.Ready allowed stack handed base plan E s own h m load) (new : H.allocates = true) :
    (∀ P : Prop, Called (H.code base) (H.reaches base) plan E s P → P) ∧ (H.Behave models base stack E s own h m handed → H.Premises models base allowed stack plan E s own h m handed) :=
  ⟨fun _ called => called r.loaded r.safe r.det r.here, fun behave => ⟨r.signs, behave, r.exits, r.given, r.permits, r.lent, r.apart, fun _ => ⟨fun no => absurd (new.symm.trans no) (by decide), r.starts⟩, fun _ => r.away, fun _ => ⟨r.heap, r.only⟩, r.landing⟩⟩
#print axioms Example.meets
#print axioms Example.meets_fixed
#print axioms Header.Ready.meets
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
