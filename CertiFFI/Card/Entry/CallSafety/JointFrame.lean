/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointSecond
public import CertiFFI.Card.Entry.CallSafety.JointUnnamed
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.Finish

/-! General steps for the generated proofs of joint_flow.py: the own frame of `N` lent bytes, one 8-byte slot at a
time, beside one written struct. A slot is a fact like the value of a register: it is known from its store on, and never promised before. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.LdstKit (storeData)
open Claim (Code)
open Claim.Memory
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {s : State} {N : Nat} {V U : Bytes} {mine : List Area}

/-- Eight bytes of the own frame, `k` bytes above the lowest lent byte, hold `x`. -/
abbrev Slot (s : State) (N : Nat) (V : Bytes) (k : Nat) (x : BitVec 64) : Prop := Saved.Spill V (below s N + BitVec.ofNat 64 k) 8 x

theorem ended {α : Type} {scope : BitVec 64 → Prop} {R : α → State → Prop} {n : Nat} {u : State} {a : α}
    (h : ∃ t, Run E n u t ∧ Recorded plan E scope n u t ∧ t.regs._PC = E.ret ∧ R a t) : GivesBack plan E scope R u a := by
  obtain ⟨t, run, log, stop, post⟩ := h
  exact ⟨n, n, t, Nat.le_refl _, run, log, stop, post⟩

/-- The stack pointer `k` bytes above the lowest lent byte, as `callStruct` asks for it. -/
theorem depth {p : BitVec 64} {k F : Nat} (h : p = below s N + BitVec.ofNat 64 k) (sum : k + F = N) : p = s.regs.SP_EL0 - BitVec.ofNat 64 F := by
  subst h sum
  unfold below
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem frame_at {p : BitVec 64} (room : StackGiven N E s) (own : (⟨true, below s N, N⟩ : Area) ∈ mine) (k size al : Nat) (fit : k + size ≤ N)
    (lane : k % al = 0) (unit : 16 % al = 0) (loc : p = below s N + BitVec.ofNat 64 k) :
    SpanAt (InAreas mine) p size al ∧ WriteNormalOK E s p size := by
  obtain ⟨h, w⟩ := FrameSlots.grantAt room.bytes k size al fit lane unit loc
  exact ⟨⟨h.low, h.aligned, fun j hj => ⟨_, own, h.covers j hj⟩⟩, w⟩

/-- A part of an area lies apart from all that the area lies apart from. -/
theorem apart_part {p q : BitVec 64} {n m k size : Nat} (h : Versions.Apart p n q m) (fit : k + size ≤ n) :
    Versions.Apart (p + BitVec.ofNat 64 k) size q m := by
  intro i hi
  have far := h i hi
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at far ⊢
  omega

/-- What a store into the own frame leaves as it was. -/
theorem frame_store {b : Block} {x : Contents b.parts} {p : BitVec 64} {k size : Nat} (loc : p = below s N + BitVec.ofNat 64 k) (fit : k + size ≤ N)
    (own : (⟨true, below s N, N⟩ : Area) ∈ mine) (clear : Versions.Apart (below s N) N (b.base s) b.size) (inside : Inside b.size b.parts)
    (mem : BlockHolds s b V x) (rest : OthersUnchanged s mine V) {f : Nat → BitVec 8} (view : U = patch V p size f) :
    BlockHolds s b U x ∧ OthersUnchanged s mine U := by
  subst loc view
  have eff := Versions.Effect.ofPatch V (below s N + BitVec.ofNat 64 k) size f
  exact ⟨mem.away eff (apart_part clear fit) inside, rest.store (a := ⟨true, below s N, N⟩) own rfl fit eff⟩

/-- A store into the struct leaves the slots of the frame as they were. -/
theorem slot_beside {b : Block} {p : BitVec 64} {k off size : Nat} {x : BitVec 64} (slot : Slot s N V k x)
    (clear : Versions.Apart (b.base s) b.size (below s N) N) (small : k + 8 ≤ N) (loc : p = b.base s + BitVec.ofNat 64 off)
    (fit : off + size ≤ b.size) {f : Nat → BitVec 8} (view : U = patch V p size f) : Slot s N U k x := by
  subst loc view
  refine slot.carry fun i hi => Versions.Effect.ofPatch V _ size f _ ?_
  have far := apart_part clear fit (k + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at far

/-- The low bits in the two forms in which the library writes them. -/
theorem low_bits_of {n : Nat} (x : BitVec 64) : x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

/-- `and w, w, #0xffff` and `#0xff` before the value is narrowed again: how gcc passes a u16 or u8. For the comparison with a model whose callee stays closed. -/
theorem mask16 (x : BitVec 64) : BitVec.setWidth 16 (BitVec.setWidth 32 x &&& 65535#32) = BitVec.setWidth 16 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (65535#32 : BitVec 32) = BitVec.setWidth 32 (BitVec.allOnes 16) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
  simp [hi, show i < 32 by omega]
theorem mask8 (x : BitVec 64) : BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 255#32) = BitVec.setWidth 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (255#32 : BitVec 32) = BitVec.setWidth 32 (BitVec.allOnes 8) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
  simp [hi, show i < 32 by omega]

/-- A part of a stored number, as a load of fewer bytes sees it. -/
theorem part_view {V : Bytes} {p : BitVec 64} {n m d : Nat} {x : BitVec (n * 8)} (whole : Versions.wordView V p n x) (fit : d + m ≤ n) :
    Versions.wordView V (p + BitVec.ofNat 64 d) m (x.extractLsb' (8 * d) (m * 8)) := by
  intro i hi
  have at' := whole (d + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine at'.trans (congrArg some ?_)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have a : 8 * i + j < m * 8 := by omega
  simp [hj, a, Nat.mul_add, Nat.add_assoc]

/-- The registers of a state in which only SP, flags or memory changed. The other parts are open, so that Lean does not compare them. -/
theorem same_g (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes) : (StateSnap.mk g sp fl V).g = g := rfl

/-- A store into the own frame leaves the other slots as they were. -/
theorem slot_keep {p : BitVec 64} {k j size : Nat} {x : BitVec 64} (slot : Slot s N V k x) (away : k + 8 ≤ j ∨ j + size ≤ k)
    (small : k + 8 ≤ 2^55 ∧ j + size ≤ 2^55) (loc : p = below s N + BitVec.ofNat 64 j) {f : Nat → BitVec 8} (view : U = patch V p size f) :
    Slot s N U k x := by
  subst view
  exact FrameSlots.carry slot away small loc f

/-- A slot of the caller's frame of `F` bytes, over a call. `d`: what the caller lends below its frame. -/
theorem slot_call {out w : StateSnap} {k F d off : Nat} {x : BitVec 64}
    (kept : ∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y)
    (slot : Slot s N out.V k x) (sum : d + F = N) (at' : d + off = k) (fit : off + 8 ≤ F) : Slot s N w.V k x := by
  have base : (frame F []).base s + BitVec.ofNat 64 off = below s N + BitVec.ofNat 64 k := by
    subst sum at'
    show s.regs.SP_EL0 - BitVec.ofNat 64 F + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (d + F) + _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have old : BlockHolds s (frame F [⟨off, 8, 1, []⟩]) out.V ((#v[x], ()) : Contents [⟨off, 8, 1, []⟩]) := by
    refine ⟨⟨fun i hi => ?_, trivial⟩, fun h => nomatch h⟩
    have hi' : i < 1 := hi
    obtain rfl : i = 0 := by omega
    show Versions.wordView out.V ((frame F []).base s + BitVec.ofNat 64 off) 8 x
    rw [base]
    exact slot
  have new : Versions.wordView w.V ((frame F []).base s + BitVec.ofNat 64 off) 8 x := (kept _ _ ?_ old).parts.1 0 Nat.one_pos
  · rw [base] at new
    exact new
  · intro p h
    obtain rfl := List.mem_singleton.mp h
    show off + 8 * 1 ≤ F
    omega

/-- The two areas of a function with a frame and one struct lie apart, both ways round. -/
theorem two_apart {b : Block} {x : Contents b.parts} (room : StackGiven N E s) (given : BlockGiven b E s x)
    (sep : ApartAll [] [(⟨true, below s N, N⟩ : Area), ⟨true, b.base s, b.size⟩]) :
    Versions.Apart (below s N) N (b.base s) b.size ∧ Versions.Apart (b.base s) b.size (below s N) N := by
  have h := sep.store (i := 0) (j := 1) (by show 0 < 2; decide) (by show 1 < 2; decide) (by decide) rfl
    (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) room.bytes.low given.low (off := 0) (n := N) (by show 0 + N ≤ N; omega)
  have h' := sep.store (i := 1) (j := 0) (by show 1 < 2; decide) (by show 0 < 2; decide) (by decide) rfl
    (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) given.low room.bytes.low (off := 0) (n := b.size) (by show 0 + b.size ≤ b.size; omega)
  have zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  rw [zero] at h h'
  exact ⟨h, h'⟩
end CertiFFI.Card.Entry.CallSafety.Joint
end
