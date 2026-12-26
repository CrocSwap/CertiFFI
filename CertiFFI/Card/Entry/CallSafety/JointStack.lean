/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Joint

/-! The function's own stack frame as one more area. Nobody promises that stack bytes can be read before they are
written, so the frame starts with NO known slot; each store into a new place adds one. The list of slots belongs to the cut point. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Claim (Code only)
open Claim.Memory PathCall
set_option autoImplicit false

variable {E : Env} {s v : State} {V U : Bytes} {F m N : Nat} {ps : List Part}

/-- The `size` bytes below the stack pointer at the entry. `ps`: the slots that were written so far. -/
abbrev frame (size : Nat) (ps : List Part) : Block := ⟨.belowSP size, size, 16, ps, .scratch, false, true⟩

theorem frame_start : BlockHolds s (frame F []) V () := ⟨trivial, fun h => nomatch h⟩

/-- No slot of `ps` meets the `n` bytes from `off` on. -/
def Free (off n : Nat) (ps : List Part) : Prop := ∀ p ∈ ps, p.offset + p.size * p.count ≤ off ∨ off + n ≤ p.offset

theorem free_updated {off n : Nat} {d : BitVec (n * 8)} : (ps : List Part) → (x : Contents ps) → Free off n ps → Updated off n d ps x x
  | [], _, _ => trivial
  | p :: ps, x, free => by
    refine ⟨fun i hi => Or.inl ⟨?_, rfl⟩, free_updated ps x.2 fun q h => free q (List.mem_cons_of_mem _ h)⟩
    have le : p.size * i + p.size ≤ p.size * p.count := by
      have := Nat.mul_le_mul_left p.size (show i + 1 ≤ p.count from hi)
      rwa [Nat.mul_succ] at this
    rcases free p (List.mem_cons_self ..) with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The first store into a place of the frame: from now on this slot is known, too. -/
theorem frame_new {x : Contents ps} {off n : Nat} {d : BitVec (n * 8)} (old : BlockHolds s (frame F ps) V x)
    (eff : Versions.Effect V U ((frame F ps).base s + BitVec.ofNat 64 off) n)
    (new : Versions.wordView U ((frame F ps).base s + BitVec.ofNat 64 off) n d) (fit : off + n ≤ F) (small : F ≤ 2^55)
    (inside : Inside F ps) (free : Free off n ps) :
    BlockHolds s (frame F (⟨off, n, 1, []⟩ :: ps)) U ((#v[d], x) : Contents (⟨off, n, 1, []⟩ :: ps)) := by
  refine ⟨⟨fun i hi => ?_, Holds.store eff new fit small ps x x inside old.parts (free_updated ps x free)⟩, fun h => nomatch h⟩
  have hi' : i < 1 := hi
  obtain rfl : i = 0 := by omega
  exact new

/-- A callee's stack bytes lie below the frame, so each slot keeps its value over the call. -/
theorem frame_call {x : Contents ps} {out w : StateSnap} {all : List Area} (now : BlockHolds s (frame F ps) out.V x) (inside : Inside F ps)
    (given : StackGiven N E s) (fit : F + m ≤ N) (sp : v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (others : ∀ q, (∀ a ∈ (⟨true, below v m, m⟩ :: all : List Area), a.written = true → ¬ Claim.bytes a.start a.size q) → w.V q = out.V q)
    (apart : ∀ a ∈ all, a.written = true → ∀ j < F, ¬ Claim.bytes a.start a.size ((frame F ps).base s + BitVec.ofNat 64 j)) :
    BlockHolds s (frame F ps) w.V x := by
  refine untouched inside now others fun a mem wr j hj => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · rintro ⟨i, hi, e⟩
    have hi' : i < m := hi
    have hj' : j < F := hj
    have e' : s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j = v.regs.SP_EL0 - BitVec.ofNat 64 m + BitVec.ofNat 64 i := e
    rw [sp] at e'
    have room := given.room
    have low := given.low
    have n := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at n
    omega
  · exact apart a mem wr j hj

/-- The caller lends the bytes below its frame to the callee. -/
theorem lend {fs : List Code} {next target pc : BitVec 64} {out : StateSnap} (enter : Entry E target pc s out v) (given : StackGiven N E s)
    (fit : F + m ≤ N) (whole : F % 16 = 0) (part : m % 16 = 0) (all : N % 16 = 0) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) :
    StackGiven m (only E fs next) v := by
  have at_v : v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F := enter.regs.sp.trans sp
  have room := given.room
  have low := given.low
  have aligned := given.aligned
  have start : below v m = below s N + BitVec.ofNat 64 (16 * ((N - F - m) / 16)) := by
    rw [below, below, at_v]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have sum : v.regs.SP_EL0.toNat = s.regs.SP_EL0.toNat - F := by
    rw [at_v, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [start]
  exact Claim.only_budget ((given.bytes.slice _ m (by omega)).carry enter.regs.walks)

/-- What the callee may write there is inside the caller's own stack area: for `outside`. -/
theorem lent_inside {q : BitVec 64} (given : StackGiven N E s) (fit : F + m ≤ N) (sp : v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (h : Claim.bytes (below v m) m q) : Claim.bytes (below s N) N q := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨N - F - m + i, by omega, ?_⟩
  have room := given.room
  have low := given.low
  rw [below, below, sp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega
end CertiFFI.Card.Entry.CallSafety.Joint
end
