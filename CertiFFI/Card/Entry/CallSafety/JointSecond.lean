/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointStack
public import CertiFFI.Card.Entry.CallSafety.JointPathAfter

/-! After the attack on the design: the callee need not name its number of steps, may have a condition
(`allowed`) and use stack; the caller keeps what it saved in its own frame. `Regs` speaks of the whole snapshot, so it also carries the slots
of the frame and the conditions that hold on every way to the cut point. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Claim (Code only)
open Claim.Memory PathCall
set_option autoImplicit false

/-- "From here it returns, with this value"; the number of instructions is not named. -/
def GivesBack {α : Type} (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (R : α → State → Prop) (u : State) (a : α) : Prop :=
  ∃ n, Comes plan E scope R n u a

variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i F N most : Nat}
  {f : Code} {reaches : List Code} {s : State} {b : Block} {r kept : Nat} {inputs : List RegBits} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins [handed b r] → Rows [] → Prop} {stack : State → Ins [handed b r] → Rows [] → Nat}
  {value : State → Ins [handed b r] → Rows [] → answer.Value × Outs [handed b r] × Results []}

/-- What is known behind the call: SP, the result with its ranges, the registers that are kept, and every slot of the caller's frame. -/
def Behind (s : State) (F kept : Nat) (answer : Answer) (results : List RegBits) (v : State) (a : answer.Value) (out w : StateSnap) : Prop :=
  w.sp = out.sp ∧ answer.Holds v w.g a (lengths [] ()) ∧ (∀ j (hj : j < 31), kept ≤ j → j ≠ 30 → w.g[j] = out.g[j]) ∧
    (∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y) ∧
    ∀ q ∈ results, q.ok w.g

theorem there_back (a c : BitVec 64) : a = c + (a - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have := a.isLt
  have := c.isLt
  omega

/-- One call to a function that updates the caller's struct, known by `Works` without a number of steps. -/
theorem callStruct {x₀ x : Contents b.parts} {mine : List Area} {pc₀ : BitVec 64} {Regs : StateSnap → Prop} {u : State}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Claim.Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (ret : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches [handed b r] [] inputs [] false kept answer results allowed stack none value) (saves : kept ≤ 30)
    (first : At E pc₀ s) (given : BlockGiven b E s x₀) (use : b.use = .update) (inside : Inside b.size b.parts)
    (free : ∀ p ∈ b.parts, p.valid = []) (mem : (⟨true, b.base s, b.size⟩ : Area) ∈ mine) (own : (⟨true, below s N, N⟩ : Area) ∈ mine)
    (ne : r ≠ 30) (room : StackGiven N E s) (fit : F + most ≤ N) (whole : F % 16 = 0) (all : N % 16 = 0)
    (clear : Versions.Apart (below s N) N (b.base s) b.size)
    (clear' : Versions.Apart (b.base s) b.size (below s N) N)
    (regs : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s ∧ out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v (x, ()) () ∧ stack v (x, ()) () ≤ most ∧ stack v (x, ()) () % 16 = 0)
    (here : Cut E s b mine (Layout.pc base t i) x Regs u) :
    ∃ out v d n, Regs out ∧ Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Run E n u d ∧ Recorded plan E (InAreas mine) n u d ∧
      Cut E s b mine (Layout.pc base t i + 4#64) (value v (x, ()) ()).2.1.1 (Behind s F kept answer results v (value v (x, ()) ()).1 out) d := by
  obtain ⟨out, k, cursor, path, snap, now, rest, known⟩ := here
  obtain ⟨pointer, sp⟩ := regs out known
  have there := present first (given.read (Or.inr use)).1 snap
  have start (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) : (handed b r).base v = b.base s :=
    (enter.argAt ne 64).trans pointer
  have spv (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F := enter.regs.sp.trans sp
  have covers (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) (q : BitVec 64) (a : Area)
      (m : a ∈ calleeAreas [handed b r] [] (stack v (x, ()) ()) v (x, ()) ()) (h : Claim.bytes a.start a.size q) :
      ∃ c ∈ mine, c.written = true ∧ Claim.bytes c.start c.size q := by
    have small := (permitted out v known enter).2.2.1
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, own, rfl, lent_inside room (by omega) (spv v enter) h⟩
    · obtain rfl := List.mem_singleton.mp m
      have h' : Claim.bytes ((handed b r).base v) b.size q := h
      rw [start v enter] at h'
      exact ⟨_, mem, rfl, h'⟩
  have supplied (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      Supplied [handed b r] [] inputs [] allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v (x, ()) () := by
    obtain ⟨numbers, may, small, part⟩ := permitted out v known enter
    refine ⟨numbers, ⟨updateAt enter given use now (valid_free _ free x) inside ne pointer there, trivial⟩, trivial, may,
      (fun _ => lend enter room (by omega) whole part all sp), ?_⟩
    intro p q hp hq lt
    have two : q < 2 := hq
    obtain rfl : q = 1 := by omega
    obtain rfl : p = 0 := by omega
    refine Or.inr (Or.inl ?_)
    show Versions.Apart (below v (stack v (x, ()) ())) (stack v (x, ()) ()) ((handed b r).base v) b.size
    rw [start v enter]
    intro j hj
    refine Nat.le_of_not_lt fun near => ?_
    have h : Claim.bytes (below v (stack v (x, ()) ())) (stack v (x, ()) ()) (b.base s + BitVec.ofNat 64 j) := by
      refine ⟨_, near, ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact there_back _ _
    obtain ⟨i', hi', e⟩ := lent_inside room (by omega) (spv v enter) h
    have far := clear j hj
    rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
    exact absurd (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi') (Nat.not_lt.mpr far)
  obtain ⟨v, d, w, n, enter, run, log, next, seen, left⟩ := callWorksSome (scope := InAreas mine) caller good det loaded live ok ret cursor path snap
    cert saves (x, ()) () supplied (fun v enter q ⟨a, m, h⟩ => by
      obtain ⟨c, hc, _, h'⟩ := covers v enter q a m h
      exact ⟨c, hc, h'⟩)
  obtain ⟨V, low, blocks, _⟩ := left.written
  have small := (permitted out v known enter).2.2.1
  refine ⟨out, v, d, _, known, enter, run, log, w, _, next, path.append run, seen,
    Joint.updated enter given.low inside now ne pointer low blocks.1, outside rest left.others (fun a m _ q h => covers v enter q a m h),
    left.sp, left.result, (fun j hj le nl => left.saved j hj le nl (fun h => nomatch h)), fun ps y fits slots => ?_, left.ranges⟩
  refine frame_call slots fits room (by omega) (spv v enter) left.others fun a m _ j hj => ?_
  obtain rfl := List.mem_singleton.mp m
  show ¬ Claim.bytes ((handed b r).base v) b.size _
  rw [start v enter]
  rintro ⟨i', hi', e⟩
  have low' := room.low
  have most_room := room.room
  have place : (frame F ps).base s + BitVec.ofNat 64 j = below s N + BitVec.ofNat 64 (N - F + j) := by
    show s.regs.SP_EL0 - BitVec.ofNat 64 F + _ = s.regs.SP_EL0 - BitVec.ofNat 64 N + _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hj' : j < F := hj
  have far := clear' (N - F + j) (by omega)
  rw [← place, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
  exact absurd (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi') (Nat.not_lt.mpr far)

/-- The loop head without a number of steps. -/
theorem loopReturns {σ α : Type} {scope : BitVec 64 → Prop} {R : α → State → Prop} (Head : σ → State → Prop) (size : σ → Nat) (value : σ → α)
    (visit : ∀ x, (∀ y, size y < size x → ∀ v, Head y v → GivesBack plan E scope R v (value y)) →
      ∀ u, Head x u → GivesBack plan E scope R u (value x)) : ∀ x u, Head x u → GivesBack plan E scope R u (value x) :=
  fun x => WellFounded.induction (C := fun x => ∀ u, Head x u → GivesBack plan E scope R u (value x)) (measure size).wf x visit
theorem GivesBack.after {α : Type} {scope : BitVec 64 → Prop} {R : α → State → Prop} {k : Nat} {u v : State} {a c : α}
    (rest : GivesBack plan E scope R v a) (run : Run E k u v) (log : Recorded plan E scope k u v) (same : a = c) : GivesBack plan E scope R u c := by
  obtain ⟨n, rest⟩ := rest
  exact ⟨k + n, rest.after run log (Nat.le_refl _) same⟩
end CertiFFI.Card.Entry.CallSafety.Joint
end
