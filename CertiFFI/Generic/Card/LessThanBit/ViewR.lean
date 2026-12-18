/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.ResidencyR
public import CertiFFI.Generic.Card.LessThanBit.Steps
public import CertiFFI.Generic.Card.LessThanBit.ContentView

/-!
# The residency-free card view XViewR (D2376 V3b-view, D2480)

XView (Defs) says the 32 bytes of each object and the 140 code bytes are EL0-readable or
fetchable. A page can be migrated, so a residency-free card invariant cannot carry that;
under XView the classifier arms for a non-resident LDP load and for a faulting fetch are
unreachable (reviewer-2 HIGH, linecert-fam, D2479/D2480). XViewR keeps XView separation,
bounds, FetchBacked and base bound, and replaces the two residency clauses by content clauses:

* LimbR: each READABLE object byte has its limb content and a Normal leaf; an absent byte
  asserts nothing (no existence or readability conjunct).
* CodeR: each FETCHABLE code byte is readable with its code content.

FetchBacked (Defs) only constrains the walk descriptors (they are backed), not the code
bytes, so it is already residency-free and is kept unchanged.

Bridges: XView.toXViewR (every XView fact transfers); LimbR.site (under TouchedRes, track,
separation and bounds, every LDP site view is recovered); CodeR.word (with the PC tie and a
fetchable PC, the code word at PC); CodeR.ofContent and limbs_of_DataC (from the OS content
views CodeC and DataC plus mapping facts, which stay caller obligations: readable fetchable
code and Normal leaves on readable data).

Drafted by linecert-fam (scratch, D2480), integrated by sve-b.
-/

@[expose] public section

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

/-- At the cycle start u, each readable byte has the specified content and a Normal leaf.
An absent byte makes no assertion about the data or the current leaf. -/
def LimbR (u : State) (p w0 w1 w2 w3 : BitVec 64) : Prop :=
  ∀ i < 32,
    let x := p + 8 + BitVec.ofNat 64 i
    (el0ReadByte? u x = some (limbByte w0 w1 w2 w3 i) ∧ NormalLeaf u x) ∨
    el0ReadByte? u x = none

namespace LimbR
variable {u : State} {p w0 w1 w2 w3 : BitVec 64}

theorem resident (h : LimbR u p w0 w1 w2 w3) (i : Nat) (hi : i < 32)
    (hr : (el0ReadByte? u (p + 8 + BitVec.ofNat 64 i)).isSome) :
    el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) = some (limbByte w0 w1 w2 w3 i) ∧
    NormalLeaf u (p + 8 + BitVec.ofNat 64 i) := by
  rcases h i hi with pair | miss
  · exact pair
  · rw [miss] at hr
    cases hr

theorem lo (h : LimbR u p w0 w1 w2 w3) (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hp : p.toNat + 40 ≤ 2 ^ 55) (hr : LdpRes (p + 8) u) : LdpView (p + 8) w0 w1 u := by
  have b := fun i (hi : i < 16) => h.resident i (by omega) (hr i hi)
  refine ⟨sep, fun i hi => ?_, fun i hi => (b i hi).2, ?_⟩
  · rw [(b i hi).1, pair16_lo w0 w1 w2 w3 i hi]
  · rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
    omega

theorem hi (h : LimbR u p w0 w1 w2 w3) (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hp : p.toNat + 40 ≤ 2 ^ 55) (hr : LdpRes (p + 24) u) : LdpView (p + 24) w2 w3 u := by
  have e : ∀ i, p + 24 + BitVec.ofNat 64 i = p + 8 + BitVec.ofNat 64 (16 + i) := fun i => by
    rw [BitVec.ofNat_add]
    ac_nf
  have b := fun i (hi : i < 16) =>
    h.resident (16 + i) (by omega) (by rw [← e]; exact hr i hi)
  refine ⟨sep, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [e, (b i hi).1, pair16_hi w0 w1 w2 w3 i hi]
  · rw [e]
    exact (b i hi).2
  · rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl]
    omega

end LimbR
end CertiFFI.Generic.Card.LessThanBit

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Export.ReadReadyView IsaWitness.Release.Export.CodeFetchView
open OSWitness.Contract OSWitness.Standard OSWitness.Machine
namespace CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

/-- The code byte is correct whenever fetchable. Execute-only pages would need a
different rule. The content view itself stays with the OS contract. -/
def CodeR (base : BitVec 64) (u : State) : Prop :=
  ∀ j < 35, ∀ i < 4,
    let x := base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i
    (el0FetchPA? u x).isSome → el0ReadByte? u x = some (cb j i)

def XViewR (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (s : State) : Prop :=
  CodeR base (seeReset s) ∧ IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s) ∧
  LimbR (seeReset s) pa a0 a1 a2 a3 ∧ LimbR (seeReset s) pb b0 b1 b2 b3 ∧
  pa.toNat + 40 ≤ 2 ^ 55 ∧ pb.toNat + 40 ≤ 2 ^ 55 ∧
  FetchBacked base (seeReset s) ∧ base.toNat + 140 ≤ 2 ^ 55

theorem CodeR.word {base : BitVec 64} {u : State} {k : Nat} (h : CodeR base u)
    (hk : k < 35) (hp : u.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hf : ∀ i < 4, (el0FetchPA? u (u.regs._PC + BitVec.ofNat 64 i)).isSome) :
    CodeAtPC u u.regs._PC (cb k 0) (cb k 1) (cb k 2) (cb k 3) := by
  have b := h k hk
  rw [hp] at hf ⊢
  have r := fun i hi => b i hi (hf i hi)
  exact ⟨by simpa using r 0 (by decide), r 1 (by decide), r 2 (by decide), r 3 (by decide),
    by simpa using hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)⟩

theorem LimbR.ofContent (O : OSContract) {k : O.K} {u : State} {p w0 w1 w2 w3 : BitVec 64}
    (hc : ∀ i < 32, O.space.content k (userSide u) (p + 8 + BitVec.ofNat 64 i) =
      some (limbByte w0 w1 w2 w3 i))
    (hn : ∀ i < 32, (el0ReadByte? u (p + 8 + BitVec.ofNat 64 i)).isSome →
      NormalLeaf u (p + 8 + BitVec.ofNat 64 i)) :
    LimbR u p w0 w1 w2 w3 := by
  intro i hi
  cases e : el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) with
  | none => exact Or.inr e
  | some b =>
    have hr : (el0ReadByte? u (p + 8 + BitVec.ofNat 64 i)).isSome := by rw [e]; rfl
    exact Or.inl ⟨read_of_content O (u := userSide u) (hc i hi) hr, hn i hi hr⟩

end CertiFFI.Generic.Card.LessThanBit

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
namespace CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

theorem LimbR.site {u : State} {g : Rs} {k : Nat}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (a : LimbR u g.x0 a0 a1 a2 a3) (b : LimbR u g.x1 b0 b1 b2 b3)
    (ha : g.x0.toNat + 40 ≤ 2 ^ 55) (hb : g.x1.toNat + 40 ≤ 2 ^ 55)
    (tr : track u.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g k)
    (hk : k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15)
    (res : TouchedRes k u) : LdpSite a0 a1 a2 a3 b0 b1 b2 b3 k u := by
  have hx := run_x01 a0 a1 a2 a3 b0 b1 b2 b3 g k (by omega)
  have x0 : (track u.regs.gpr).x0 = g.x0 := by rw [tr, hx.1]
  have x1 : (track u.regs.gpr).x1 = g.x1 := by rw [tr, hx.2]
  have r := res.2
  rcases hk with rfl | rfl | rfl | rfl
  · change LdpView (ldpVA ldpF0 u) b0 b1 u
    change LdpRes (ldpVA ldpF0 u) u at r
    have e : ldpVA ldpF0 u = g.x1 + 8 := by
      rw [← x1]
      simp [ldpVA, ldpF0, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track,
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset]
      decide
    rw [e] at r ⊢
    exact b.lo sep hb r
  · change LdpView (ldpVA ldpF1 u) a0 a1 u
    change LdpRes (ldpVA ldpF1 u) u at r
    have e : ldpVA ldpF1 u = g.x0 + 8 := by
      rw [← x0]
      simp [ldpVA, ldpF1, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track,
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset]
      decide
    rw [e] at r ⊢
    exact a.lo sep ha r
  · change LdpView (ldpVA ldpF12 u) a2 a3 u
    change LdpRes (ldpVA ldpF12 u) u at r
    have e : ldpVA ldpF12 u = g.x0 + 24 := by
      rw [← x0]
      simp [ldpVA, ldpF12, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track,
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset]
      decide
    rw [e] at r ⊢
    exact a.hi sep ha r
  · change LdpView (ldpVA ldpF15 u) b2 b3 u
    change LdpRes (ldpVA ldpF15 u) u at r
    have e : ldpVA ldpF15 u = g.x1 + 24 := by
      rw [← x1]
      simp [ldpVA, ldpF15, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track,
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset]
      decide
    rw [e] at r ⊢
    exact b.hi sep hb r
end CertiFFI.Generic.Card.LessThanBit

open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Export.ReadReadyView
open OSWitness.Contract OSWitness.Standard OSWitness.Machine
namespace CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

theorem CodeR.ofContent (O : OSContract) {k : O.K} {u : State} {base : BitVec 64}
    (hc : CodeC O base k (userSide u))
    (hr : ∀ j < 35, ∀ i < 4,
      let x := base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i
      (el0FetchPA? u x).isSome → (el0ReadByte? u x).isSome) :
    CodeR base u := by
  intro j hj i hi
  dsimp only
  intro hf
  apply read_of_content O (u := userSide u) (k := k) _ (hr j hj i hi hf)
  obtain ⟨h0, h1, h2, h3⟩ := hc j hj
  match i with
  | 0 => simpa using h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | i + 4 => omega

theorem LimbR.iff_read {u : State} {p w0 w1 w2 w3 : BitVec 64} :
    LimbR u p w0 w1 w2 w3 ↔
    ∀ i < 32, ∀ b, el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) = some b →
      b = limbByte w0 w1 w2 w3 i ∧ NormalLeaf u (p + 8 + BitVec.ofNat 64 i) := by
  constructor
  · intro h i hi b r
    have t := h.resident i hi (by rw [r]; rfl)
    exact ⟨Option.some.inj (r.symm.trans t.1), t.2⟩
  · intro h i hi
    cases e : el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) with
    | none => exact .inr e
    | some b =>
      obtain ⟨rfl, hn⟩ := h i hi b e
      exact .inl ⟨e, hn⟩
end CertiFFI.Generic.Card.LessThanBit

namespace CertiFFI.Generic.Card.LessThanBit
theorem XView.toXViewR {s : State} {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (h : XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s) :
    XViewR base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s := by
  obtain ⟨code, sep, a, b, ba, bb, bk, lo⟩ := h
  refine ⟨?_, sep, fun i hi => .inl (a i hi), fun i hi => .inl (b i hi), ba, bb, bk, lo⟩
  intro j hj i hi
  dsimp only
  intro _
  obtain ⟨r0, r1, r2, r3, _⟩ := code j hj
  match i with
  | 0 => simpa using r0
  | 1 => exact r1
  | 2 => exact r2
  | 3 => exact r3
  | i + 4 => omega
end CertiFFI.Generic.Card.LessThanBit

namespace CertiFFI.Generic.Card.LessThanBit
/-- DataC fixes the bytes even when absent. Non-Device attributes are separate
mapping facts, required only on readable bytes. -/
theorem limbs_of_DataC (O : OSContract) {k : O.K} {u : State}
    {pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hd : DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k (userSide u))
    (hn : ∀ p, p = pa ∨ p = pb → ∀ i < 32,
      (el0ReadByte? u (p + 8 + BitVec.ofNat 64 i)).isSome →
      NormalLeaf u (p + 8 + BitVec.ofNat 64 i)) :
    LimbR u pa a0 a1 a2 a3 ∧ LimbR u pb b0 b1 b2 b3 :=
  ⟨LimbR.ofContent O (k := k) (fun i hi => (hd i hi).1) (hn pa (.inl rfl)),
   LimbR.ofContent O (k := k) (fun i hi => (hd i hi).2) (hn pb (.inr rfl))⟩
end CertiFFI.Generic.Card.LessThanBit

namespace CertiFFI.Generic.Card.LessThanBit
/-- The inputs ExitRB.card_exit_classify takes besides InvR, HostCfg and RouteQuiet
(separation and the two object bounds) come from XViewR; no residency is used. -/
theorem XViewR.classifyInputs {s : State} {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (h : XViewR base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s) :
    IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s) ∧
      pa.toNat + 40 ≤ 2 ^ 55 ∧ pb.toNat + 40 ≤ 2 ^ 55 :=
  ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
end CertiFFI.Generic.Card.LessThanBit

end
