/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCall

/-! # Saved registers, in proofs by hand
A function that uses x19 to x30 saves them on its stack and brings them back before it returns. The claim asks for that: at the return x18 to x30 and SP are as at
entry (`Back`). A claim with `free18 := true` leaves x18 out (`Left.free18`). The command `memory` writes these steps itself. Where you prove a way by hand, use the rules `Held....` here: one line for each instruction.

`Held s F K T os L ds t` says where the function stands at the moment `t`:
- `s` is the state at entry. `F` is the function's own frame in bytes, `K` what it leaves below for the functions that it calls; `stack` of the claim is `K + F`.
- `L` is the list of the saved registers: `(19, 16)` means that the 8 bytes at SP + 16 hold what x19 was at entry.
- `ds` are the registers from x18 on that may differ from entry. A saved register leaves this list when it is loaded again. At the return the list is empty.
- `T` and `os` are the areas and the contents of the memory of the claim, as in `Now`.

Each rule for a load or a store gives two things: what the step proof of `paths` asks for there (the area, the permission, SP a multiple of 16), and `Held` for the
state behind the instruction. The premise `step` is the line of `plain` for this instruction, `is` is `rfl`.
What is not here: `str` and `stp` save only registers from x18 on that are still as at entry. There is no rule for another value in the frame (an argument, a result
that is kept over a call, `stp x19, x0`), for a place of 4 bytes, or for d8 to d15. And the frame must begin with `stp x, y, [sp, #-F]!` and end with
`ldp x, y, [sp], #F`. -/

@[expose] public section
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export IsaWitness.Std
open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.KitStp (stpLE)
namespace CertiFFI.Card.Entry.CallSafety.SavedRegisters
open Claim Claim.Memory
open Saved (Spill)
set_option autoImplicit false
noncomputable section

/-! ## 1. The frame -/

/-- The saved registers: number of the register, and its place in bytes above SP. -/
abbrev Layout := List (Nat × Nat)

def addr (b : BitVec 64) (k : Nat) := b + BitVec.ofNat 64 k

/-- Each place of the list lies in the frame and holds, byte for byte, what the register was at entry. -/
def Stored (s : State) (F : Nat) (L : Layout) (V : Bytes) : Prop :=
  ∀ r k, (r,k) ∈ L → k + 8 ≤ F ∧ ∃ hr : r < 31,
    Spill V (addr (below s F) k) 8 s.regs.gpr[r]

/-- The `n` bytes at `j` meet no place of the list. -/
def Free (L : Layout) (j n : Nat) : Bool :=
  L.all fun p => decide (p.2 + 8 ≤ j ∨ j + n ≤ p.2)

/-- SP, the saved values, and the registers that are still as at entry. -/
structure Frame (s : State) (F : Nat) (L : Layout) (ds : List Nat) (t : StateSnap) : Prop where
  sp : t.sp = below s F
  slots : Stored s F L t.V
  regs : KeptBut ds s t.g

/-- The frame, and beside it the memory of the blocks. -/
structure Held (s : State) (F K : Nat) (T : List Area) (os : List Obj) (L : Layout) (ds : List Nat) (t : StateSnap) : Prop extends Frame s F L ds t where
  now : Now s T (stackObj s (K + F) :: os) t.V
  low : K % 16 = 0

/-- Behind the last instruction: SP is as at entry, and so are the registers from x18 on, but for those in `ds`. -/
structure Left (s : State) (ds : List Nat) (t : StateSnap) : Prop where
  sp : t.sp = s.regs.SP_EL0
  regs : KeptBut ds s t.g

/-- What the claim asks for at the return, when it does not leave x18 out. -/
structure Back (s : State) (t : StateSnap) : Prop where
  sp : t.sp = s.regs.SP_EL0
  kept : Kept 18 s t.g
  clean : KeptBut [] s t.g

variable {s : State} {F K j k n r q al : Nat} {L : Layout} {ds : List Nat} {E : Env} {T : List Area} {os os' : List Obj}
  {t u : StateSnap} {V U : Bytes} {x y : BitVec 64} {g : Vector (BitVec 64) 31} {f : StateSnap → StateSnap}

theorem Stored.cons (h : Stored s F L V) (fit : k + 8 ≤ F) (hr : r < 31)
    (val : Spill V (addr (below s F) k) 8 s.regs.gpr[r]) :
    Stored s F ((r,k) :: L) V := by
  intro a b mem
  rcases List.mem_cons.mp mem with e | m
  · cases e
    exact ⟨fit, hr, val⟩
  · exact h a b m

theorem Stored.afterPatch (h : Stored s F L V) (small : F ≤ 2^55) (fit : j + n ≤ F)
    (free : Free L j n = true) (f : Nat → BitVec 8) :
    Stored s F L (patch V (addr (below s F) j) n f) := by
  intro a b m
  obtain ⟨bound, hr, val⟩ := h a b m
  have away : b + 8 ≤ j ∨ j + n ≤ b := of_decide_eq_true (List.all_eq_true.mp free _ m)
  exact ⟨bound, hr, FrameSlots.carry val away ⟨Nat.le_trans bound small, Nat.le_trans fit small⟩ rfl f⟩

theorem Frame.start (s : State) (F : Nat) (V : Bytes) (fl : Option (BitVec 4)) :
    Frame s F [] [] ⟨s.regs.gpr, below s F, fl, V⟩ :=
  ⟨rfl, (fun _ _ h => nomatch h), fun _ _ _ _ => rfl⟩

/-- A register is written: it may differ from now on. Number 31 as a target is no register (xzr). -/
def mark (r : Nat) (ds : List Nat) := if 18 ≤ r ∧ r < 31 then r :: ds else ds

/-- A register is loaded again. -/
def clear (r : Nat) (ds : List Nat) := ds.filter (· != r)

theorem Frame.write (h : Frame s F L ds t) (r : Nat) (u : StateSnap) {v : BitVec 64}
    (step : u = ⟨t.g.setIfInBounds r v, t.sp, t.fl, t.V⟩) :
    Frame s F L (mark r ds) u := by
  subst u
  refine ⟨h.sp, h.slots, ?_⟩
  intro i hi lo m
  have p : r ≠ i ∧ i ∉ ds := by
    unfold mark at m
    split at m
    · simp only [List.mem_cons, not_or] at m
      exact ⟨Ne.symm m.1, m.2⟩
    · exact ⟨by omega, m⟩
  dsimp only
  rw [Vector.getElem_setIfInBounds, ite_eq_right p.1]
  exact h.regs i hi lo p.2

private theorem restore (h : KeptBut ds s g) (hr : r < 31) (val : x = s.regs.gpr[r]) :
    KeptBut (clear r ds) s (g.setIfInBounds r x) := by
  intro i hi lo m
  rw [Vector.getElem_setIfInBounds]
  split
  · subst i
    exact val
  · apply h i hi lo
    intro bad
    exact m (List.mem_filter.mpr ⟨bad, by simp [Ne.symm (by assumption : r ≠ i)]⟩)

theorem Frame.finish (h : Frame s F L ds t) (u : StateSnap) (regs : u.g = t.g) (pop : u.sp = addr t.sp F) : Left s ds u :=
  ⟨by rw [pop, h.sp, addr, below, BitVec.sub_add_cancel], by rw [regs]; exact h.regs⟩

/-- Every saved register is loaded again. -/
theorem Left.back (h : Left s ds t) (done : ds = []) : Back s t := by
  subst ds
  exact ⟨h.sp, fun i hi lo => h.regs i hi lo (by simp), h.regs⟩

/-- The same for a claim with `free18 := true`: x18 may differ, for example because a called function changed it. -/
theorem Left.free18 (h : Left s ds t) (done : ds.all (· == 18) = true) : ∀ j (hj : j < 31), 18 ≤ j → j ≠ 18 → t.g[j] = s.regs.gpr[j] :=
  fun j hj lo no => h.regs j hj lo fun m => no (by simpa using List.all_eq_true.mp done j m)

/-- A register that is still as at entry, so that saving it saves the value of entry. -/
abbrev Source (ds : List Nat) (r : Nat) := r < 31 ∧ 18 ≤ r ∧ r ∉ ds

private theorem addr_next (b : BitVec 64) (k : Nat) : addr b k + 8#64 = addr b (k+8) := by
  rw [addr, addr, BitVec.add_assoc, BitVec.ofNat_add]

theorem Frame.str (h : Frame s F L ds t) (r k : Nat) (u : StateSnap)
    (src : Source ds r) (fit : k + 8 ≤ F ∧ F ≤ 2^55) (free : Free L k 8 = true)
    (step : u = ⟨t.g, t.sp, t.fl, patch t.V (addr t.sp k) 8
      (fun i => (t.g[r]'src.1).extractLsb' (8 * i) 8)⟩) :
    Frame s F ((r,k) :: L) ds u := by
  subst u
  refine ⟨h.sp, ?_, h.regs⟩
  dsimp only
  rw [h.sp, h.regs r src.1 src.2.1 src.2.2]
  apply (h.slots.afterPatch fit.2 fit.1 free _).cons fit.1 src.1
  exact Spill.store _ _ 8 _ (by decide)

theorem Frame.stp (h : Frame s F L ds t) (r q k : Nat) (u : StateSnap)
    (a : Source ds r) (b : Source ds q) (fit : k + 16 ≤ F ∧ F ≤ 2^55)
    (free : Free L k 16 = true)
    (step : u = ⟨t.g, t.sp, t.fl, patch t.V (addr t.sp k) 16
      (fun i => (stpLE (t.g[r]'a.1) (t.g[q]'b.1)).extractLsb' (8 * i) 8)⟩) :
    Frame s F ((r,k) :: (q,k+8) :: L) ds u := by
  subst u
  refine ⟨h.sp, ?_, h.regs⟩
  dsimp only
  rw [h.sp, h.regs r a.1 a.2.1 a.2.2, h.regs q b.1 b.2.1 b.2.2]
  simp only [IsaWitness.Release.Export.Walk.stp_pair]
  obtain ⟨lo, hi⟩ := (Spill.store t.V (addr (below s F) k) 16
    (pair16 (s.regs.gpr[r]'a.1) (s.regs.gpr[q]'b.1)) (by decide)).split
  rw [addr_next] at hi
  exact ((h.slots.afterPatch fit.2 fit.1 free _).cons (by omega) b.1 hi).cons
    (by omega) a.1 lo

theorem Frame.enter (s : State) (F r q : Nat) (t u : StateSnap)
    (g : t.g = s.regs.gpr) (sp : t.sp = s.regs.SP_EL0)
    (a : Source [] r) (b : Source [] q) (fit : 16 ≤ F ∧ F ≤ 2^55)
    (step : u = ⟨t.g, t.sp - BitVec.ofNat 64 F, none,
      patch t.V (t.sp - BitVec.ofNat 64 F) 16
      (fun i => (stpLE (t.g[r]'a.1) (t.g[q]'b.1)).extractLsb' (8 * i) 8)⟩) :
    Frame s F [(r,0),(q,8)] [] u := by
  apply (Frame.start s F t.V none).stp r q 0 u a b fit (by decide)
  rw [step, g, sp]
  simp only [addr, BitVec.add_zero, below]

/-- The bytes may be read, and they hold the value of entry. -/
theorem Frame.readWord (h : Frame s F L ds t) (room : StackGiven F E s)
    (m : (r,k) ∈ L) (hr : r < 31) :
    ReadOK s t.V (addr t.sp k) 8 s.regs.gpr[r] := by
  obtain ⟨fit, _, val⟩ := h.slots r k m
  rw [h.sp]
  exact FrameSlots.readWord room.bytes fit rfl val

theorem Frame.readPair (h : Frame s F L ds t) (room : StackGiven F E s)
    (a : (r,k) ∈ L) (b : (q,k+8) ∈ L) (hr : r < 31) (hq : q < 31) :
    ReadOK s t.V (addr t.sp k) 16 (pair16 s.regs.gpr[r] s.regs.gpr[q]) := by
  obtain ⟨_, _, lo⟩ := h.slots r k a
  obtain ⟨fit, _, hi⟩ := h.slots q (k+8) b
  rw [h.sp]
  exact FrameSlots.readPair room.bytes fit rfl lo hi

/-- Any legal load has the unique value in the saved bytes. -/
theorem Frame.value (h : Frame s F L ds t) (m : (r,k) ∈ L)
    (ld : Spill t.V (addr t.sp k) 8 x) : ∃ hr : r < 31, x = s.regs.gpr[r] := by
  obtain ⟨_, hr, val⟩ := h.slots r k m
  rw [h.sp] at ld
  exact ⟨hr, ld.unique val⟩

theorem Frame.ldr (h : Frame s F L ds t) (r k : Nat) (u : StateSnap)
    (m : (r,k) ∈ L) (ld : ReadOK s t.V (addr t.sp k) 8 x)
    (step : u = ⟨t.g.setIfInBounds r x, t.sp, t.fl, t.V⟩) :
    Frame s F L (clear r ds) u := by
  obtain ⟨hr, val⟩ := h.value m ld.bytes
  subst u
  exact ⟨h.sp, h.slots, restore h.regs hr val⟩

theorem Frame.ldp (h : Frame s F L ds t) (r q k : Nat) (u : StateSnap)
    (a : (r,k) ∈ L) (b : (q,k+8) ∈ L)
    (ld : ReadOK s t.V (addr t.sp k) 16 (pair16 x y))
    (step : u = ⟨(t.g.setIfInBounds r x).setIfInBounds q y, t.sp, t.fl, t.V⟩) :
    Frame s F L (clear q (clear r ds)) u := by
  have both : Spill t.V (addr t.sp k) 16 (pair16 x y) := ld.bytes
  obtain ⟨lo, hi⟩ := both.split
  rw [addr_next] at hi
  obtain ⟨hr, vx⟩ := h.value a lo
  obtain ⟨hq, vy⟩ := h.value b hi
  subst u
  exact ⟨h.sp, h.slots, restore (restore h.regs hr vx) hq vy⟩

theorem Frame.ldpPost (h : Frame s F L ds t) (r q : Nat) (u : StateSnap)
    (a : (r,0) ∈ L) (b : (q,8) ∈ L)
    (ld : ReadOK s t.V t.sp 16 (pair16 x y))
    (step : u = ⟨(t.g.setIfInBounds r x).setIfInBounds q y, addr t.sp F, t.fl, t.V⟩) : Left s (clear q (clear r ds)) u := by
  have rd : ReadOK s t.V (addr t.sp 0) 16 (pair16 x y) := by
    simpa only [addr, BitVec.add_zero] using ld
  have last := h.ldp r q 0 ⟨_, _, _, _⟩ a b rd rfl
  subst u
  exact last.finish _ rfl rfl

/-! ## 2. The frame in the words of the library (`Saves`, `Now`), with the `K` bytes below it -/

/-- Map each register to the value to put in a Claim.Memory.Slots list.
    Stored supplies the bound needed to read the register. -/
def asSlot (s : State) (K : Nat) (p : Nat × Nat) : Nat × SlotVal :=
  (K + p.2, .x (if h : p.1 < 31 then s.regs.gpr[p.1] else 0))

/-- The saved registers as `Now.call` and the file `Memory.lean` name them: places counted from the lowest byte of the whole stack. -/
def callSlots (s : State) (K : Nat) (L : Layout) : Slots := L.map (asSlot s K)

theorem shiftBase (s : State) (K F k : Nat) :
    below s (K+F) + BitVec.ofNat 64 (K+k) = addr (below s F) k := by
  unfold below addr
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 K) (BitVec.ofNat 64 F),
    ← BitVec.sub_sub, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem Stored.toSaves (h : Stored s F L V) (K : Nat) :
    Saves s (K+F) (callSlots s K L) V := by
  intro p m
  obtain ⟨⟨r,k⟩, mem, rfl⟩ := List.mem_map.mp m
  obtain ⟨fit, hr, bytes⟩ := h r k mem
  simp only [asSlot, dite_eq_left hr, SlotVal.bytes, SlotVal.value, shiftBase]
  exact ⟨by omega, bytes⟩

theorem Stored.ofReturned (old : Stored s F L V)
    (returned : Saves s (K+F) (callSlots s K L) U) : Stored s F L U := by
  intro r k mem
  obtain ⟨fit, hr, _⟩ := old r k mem
  have bytes := (returned _ (List.mem_map_of_mem (f := asSlot s K) mem)).2
  simp only [asSlot, dite_eq_left hr, SlotVal.bytes, SlotVal.value, shiftBase] at bytes
  exact ⟨fit, hr, bytes⟩

theorem Frame.callSP (h : Frame s F L ds t) (K : Nat) :
    t.sp = below s (K+F) + BitVec.ofNat 64 K := by
  rw [h.sp]
  simpa only [Nat.add_zero, addr, BitVec.add_zero] using (shiftBase s K F 0).symm

/-- Of `K + F` bytes that are lent, the upper `F`. -/
private theorem callerGrant {E : Env} (room : StackGiven (K+F) E s) (aligned : K % 16 = 0) :
    StackGiven F E s := by
  have fit := room.room
  refine ⟨?_, by omega, room.low, room.aligned⟩
  have slice := room.bytes.slice (K / 16) F (by omega)
  have base : below s F = below s (K+F) + BitVec.ofNat 64 K := by
    simpa only [Nat.add_zero, addr, BitVec.add_zero] using (shiftBase s K F 0).symm
  rw [show 16 * (K / 16) = K by omega, ← base] at slice
  exact slice

theorem Frame.place (h : Frame s F L ds t) (K k : Nat) : t.sp + BitVec.ofNat 64 k = below s (K + F) + BitVec.ofNat 64 (K + k) := by
  rw [h.sp]; exact (shiftBase s K F k).symm

private theorem frame_small (room : StackGiven (K + F) E s) : F ≤ 2^55 := Nat.le_trans (Nat.le_add_left F K) (Nat.le_trans room.room room.low)

theorem Frame.aligned (h : Frame s F L ds t) (room : StackGiven (K + F) E s) (low : K % 16 = 0) : stackOK t.sp 31 :=
  stack_ok room (h.callSP K) (Nat.le_add_right K F) low

private theorem lane_ok (low : K % 16 = 0) (lane : k % al = 0) (unit : 16 % al = 0) : (K + k) % al = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero unit) (Nat.dvd_of_mod_eq_zero low)) (Nat.dvd_of_mod_eq_zero lane))

/-! ## 3. One rule for each instruction
`left`, `right` and `value` say which registers are saved. Lean fills them in; they stand apart so that it names them when they are wrong. -/

/-- `stp x, y, [sp, #-F]!`, the first instruction. -/
theorem Held.enter {v w : StateSnap → BitVec 64} (F K : Nat) (room : StackGiven (K + F) E s) (now : Now s T (stackObj s (K + F) :: os) t.V) (r q : Nat) (u : StateSnap)
    (g : t.g = s.regs.gpr) (sp : t.sp = s.regs.SP_EL0) (a : Source [] r) (b : Source [] q)
    (fit : 16 ≤ F) (whole : F % 16 = 0) (low : K % 16 = 0)
    (step : ∀ z : StateSnap, f z = ⟨z.g, z.sp - BitVec.ofNat 64 F, none, patch z.V (z.sp - BitVec.ofNat 64 F) 16 (fun i => (stpLE (v z) (w z)).extractLsb' (8 * i) 8)⟩)
    (is : u = f t)
    (left : ∀ z, v z = z.g[r]'a.1 := by exact fun _ => rfl) (right : ∀ z, w z = z.g[q]'b.1 := by exact fun _ => rfl) :
    (SpanAt (InAreas T) (t.sp + -BitVec.ofNat 64 F) 16 16 ∧ WriteNormalOK E s (t.sp + -BitVec.ofNat 64 F) 16 ∧ stackOK t.sp 31) ∧ Held s F K T os [(r, 0), (q, 8)] [] u := by
  have step := is.trans (step t); rw [left, right] at step
  have at_ : t.sp + -BitVec.ofNat 64 F = t.sp - BitVec.ofNat 64 F := (BitVec.sub_eq_add_neg _ _).symm
  have at0 : t.sp + -BitVec.ofNat 64 F = below s (K + F) + BitVec.ofNat 64 (K + 0) := by rw [at_, sp, shiftBase, addr, BitVec.add_zero]; rfl
  have c := Now.pushTwo now room (Saves.none _ _ _) at0 rfl (k := K + 0) (al := 16) (by omega) low rfl rfl
    (d := stpLE (t.g[r]'a.1) (t.g[q]'b.1)) (IsaWitness.Release.Export.Walk.stp_pair _ _)
  refine ⟨⟨c.1, c.2.1, stack_ok room (k := K + F) (sp.trans (FrameSlots.top _ _)) (Nat.le_refl _) (by omega)⟩, Frame.enter s F r q t u g sp a b ⟨fit, frame_small room⟩ step, ?_, low⟩
  have n := c.2.2.1
  rw [at_] at n; rw [step]; exact n

/-- `str x, [sp, #k]` -/
theorem Held.str {v : StateSnap → BitVec 64} (h : Held s F K T os L ds t) (room : StackGiven (K + F) E s) (r k : Nat) (u : StateSnap)
    (src : Source ds r) (fit : k + 8 ≤ F) (lane : k % 8 = 0) (free : Free L k 8 = true)
    (step : ∀ a : StateSnap, f a = ⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofNat 64 k) 8 (fun i => (v a).extractLsb' (8 * i) 8)⟩)
    (is : u = f t) (value : ∀ a, v a = a.g[r]'src.1 := by exact fun _ => rfl) :
    (SpanAt (InAreas T) (t.sp + BitVec.ofNat 64 k) 8 8 ∧ WriteNormalOK E s (t.sp + BitVec.ofNat 64 k) 8 ∧ stackOK t.sp 31) ∧ Held s F K T os ((r, k) :: L) ds u := by
  have step := is.trans (step t); rw [value] at step
  have a := Now.push h.now room (Saves.none _ _ _) (h.place K k) (by omega) (lane_ok h.low lane rfl) rfl (d := t.g[r]'src.1) rfl
  refine ⟨⟨a.1, a.2.1, h.aligned room h.low⟩, h.toFrame.str r k u src ⟨fit, frame_small room⟩ free step, ?_, h.low⟩
  rw [step]; exact a.2.2.1

/-- `stp x, y, [sp, #k]` -/
theorem Held.stp {v w : StateSnap → BitVec 64} (h : Held s F K T os L ds t) (room : StackGiven (K + F) E s) (r q k : Nat) (u : StateSnap)
    (a : Source ds r) (b : Source ds q) (fit : k + 16 ≤ F) (lane : k % al = 0) (unit : 16 % al = 0) (free : Free L k 16 = true)
    (step : ∀ z : StateSnap, f z = ⟨z.g, z.sp, z.fl, patch z.V (z.sp + BitVec.ofNat 64 k) 16 (fun i => (stpLE (v z) (w z)).extractLsb' (8 * i) 8)⟩)
    (is : u = f t)
    (left : ∀ z, v z = z.g[r]'a.1 := by exact fun _ => rfl) (right : ∀ z, w z = z.g[q]'b.1 := by exact fun _ => rfl) :
    (SpanAt (InAreas T) (t.sp + BitVec.ofNat 64 k) 16 al ∧ WriteNormalOK E s (t.sp + BitVec.ofNat 64 k) 16 ∧ stackOK t.sp 31) ∧ Held s F K T os ((r, k) :: (q, k + 8) :: L) ds u := by
  have step := is.trans (step t); rw [left, right] at step
  have c := Now.pushTwo h.now room (Saves.none _ _ _) (h.place K k) rfl (by omega) (lane_ok h.low lane unit) unit rfl
    (d := stpLE (t.g[r]'a.1) (t.g[q]'b.1)) (IsaWitness.Release.Export.Walk.stp_pair _ _)
  refine ⟨⟨c.1, c.2.1, h.aligned room h.low⟩, h.toFrame.stp r q k u a b ⟨fit, frame_small room⟩ free step, ?_, h.low⟩
  rw [step]; exact c.2.2.1

/-- An instruction that writes a register only. -/
theorem Held.write (h : Held s F K T os L ds t) (r : Nat) (u : StateSnap) {v : StateSnap → BitVec 64}
    (step : ∀ a : StateSnap, f a = ⟨a.g.setIfInBounds r (v a), a.sp, a.fl, a.V⟩) (is : u = f t) : Held s F K T os L (mark r ds) u := by
  have step := is.trans (step t)
  exact ⟨h.toFrame.write r u step, by rw [step]; exact h.now, h.low⟩

/-- An instruction that changes neither registers nor memory, such as a comparison. -/
theorem Held.flags (h : Held s F K T os L ds t) (u : StateSnap) (g : u.g = t.g) (sp : u.sp = t.sp) (V : u.V = t.V) : Held s F K T os L ds u :=
  ⟨⟨sp.trans h.sp, by rw [V]; exact h.slots, by rw [g]; exact h.regs⟩, by rw [V]; exact h.now, h.low⟩

/-- A store into a block: object number `i` behind the stack. `now` comes from the rule for the store. -/
theorem Held.store (h : Held s F K T os L ds t) (room : StackGiven (K + F) E s) (i : Nat) {o : Obj} (u : StateSnap) (g : u.g = t.g) (sp : u.sp = t.sp)
    (now : Now s T (stackObj s (K + F) :: os') u.V) (there : os[i]? = some o) (written : o.area.written = true) {off n : Nat} (fit : off + n ≤ o.area.size)
    {p : BitVec 64} (at_ : p = o.area.start + BitVec.ofNat 64 off) (eff : Versions.Effect t.V u.V p n) : Held s F K T os' L ds u :=
  ⟨⟨sp.trans h.sp, h.slots.ofReturned (Now.apartStack h.now room (h.slots.toSaves K) (i := i) there written fit at_ eff), by rw [g]; exact h.regs⟩, now, h.low⟩

/-- `ldr x, [sp, #k]`: the read gives the value at entry. -/
theorem Held.ldr (h : Held s F K T os L ds t) (room : StackGiven (K + F) E s) (r k : Nat) (u : StateSnap) (hr : r < 31) (m : (r, k) ∈ L) (lane : k % 8 = 0)
    (step : ∀ a : StateSnap, f a = ⟨a.g.setIfInBounds r s.regs.gpr[r], a.sp, a.fl, a.V⟩) (is : u = f t) :
    (SpanAt (InAreas T) (t.sp + BitVec.ofNat 64 k) 8 8 ∧ ReadOK s t.V (t.sp + BitVec.ofNat 64 k) 8 s.regs.gpr[r] ∧ stackOK t.sp 31) ∧ Held s F K T os L (clear r ds) u := by
  have step := is.trans (step t)
  have rd := h.toFrame.readWord (callerGrant room h.low) m hr
  have fit := (h.slots r k m).1
  have a := Now.push h.now room (Saves.none _ _ _) (h.place K k) (by omega) (lane_ok h.low lane rfl) rfl (d := (0 : BitVec 64)) rfl
  exact ⟨⟨a.1, rd, h.aligned room h.low⟩, h.toFrame.ldr r k u m rd step, by rw [step]; exact h.now, h.low⟩

/-- `ldp x, y, [sp, #k]` -/
theorem Held.ldp (h : Held s F K T os L ds t) (room : StackGiven (K + F) E s) (r q k : Nat) (u : StateSnap) (hr : r < 31) (hq : q < 31)
    (a : (r, k) ∈ L) (b : (q, k + 8) ∈ L) (lane : k % al = 0) (unit : 16 % al = 0)
    (step : ∀ z : StateSnap, f z = ⟨(z.g.setIfInBounds r s.regs.gpr[r]).setIfInBounds q s.regs.gpr[q], z.sp, z.fl, z.V⟩)
    (is : u = f t) :
    (SpanAt (InAreas T) (t.sp + BitVec.ofNat 64 k) 16 al ∧ ReadOK s t.V (t.sp + BitVec.ofNat 64 k) 16 (pair16 s.regs.gpr[r] s.regs.gpr[q]) ∧ stackOK t.sp 31) ∧ Held s F K T os L (clear q (clear r ds)) u := by
  have step := is.trans (step t)
  have rd := h.toFrame.readPair (callerGrant room h.low) a b hr hq
  have fit := (h.slots q (k + 8) b).1
  have c := Now.pushTwo h.now room (Saves.none _ _ _) (h.place K k) rfl (by omega) (lane_ok h.low lane unit) unit rfl (x := 0) (y := 0) rfl
  exact ⟨⟨c.1, rd, h.aligned room h.low⟩, h.toFrame.ldp r q k u a b rd step, by rw [step]; exact h.now, h.low⟩

/-- `ldp x, y, [sp], #F`, the last one. Then `Left.back` or `Left.free18`: this is where a register that was not loaded again is refused. -/
theorem Held.leave (h : Held s F K T os L ds t) (room : StackGiven (K + F) E s) (r q : Nat) (u : StateSnap) (hr : r < 31) (hq : q < 31)
    (a : (r, 0) ∈ L) (b : (q, 8) ∈ L) (unit : 16 % al = 0)
    (step : ∀ z : StateSnap, f z = ⟨(z.g.setIfInBounds r s.regs.gpr[r]).setIfInBounds q s.regs.gpr[q], z.sp + BitVec.ofNat 64 F, z.fl, z.V⟩)
    (is : u = f t) :
    (SpanAt (InAreas T) t.sp 16 al ∧ ReadOK s t.V t.sp 16 (pair16 s.regs.gpr[r] s.regs.gpr[q]) ∧ stackOK t.sp 31) ∧ Left s (clear q (clear r ds)) u ∧ Now s T (stackObj s (K + F) :: os) u.V := by
  have step := is.trans (step t)
  obtain ⟨asks, _⟩ := h.ldp (al := al) (f := fun z => ⟨(z.g.setIfInBounds r s.regs.gpr[r]).setIfInBounds q s.regs.gpr[q], z.sp, z.fl, z.V⟩)
    room r q 0 _ hr hq a b (Nat.zero_mod _) unit (fun _ => rfl) rfl
  rw [BitVec.add_zero] at asks
  exact ⟨asks, h.toFrame.ldpPost r q u a b asks.2.1 step, by rw [step]; exact h.now⟩

/-! ## 4. At a call and between two ways -/

/-- For `Now.call`, and for the premises of `From…` in `Memory.lean`. -/
theorem Held.saves (h : Held s F K T os L ds t) : Saves s (K + F) (callSlots s K L) t.V := h.slots.toSaves K

theorem Held.bottom (h : Held s F K T os L ds t) : t.sp = below s (K + F) + BitVec.ofNat 64 K := h.callSP K

/-- The registers that need not be as at entry, in another order or more of them. -/
theorem Held.but (h : Held s F K T os L ds t) (ds' : List Nat) (all : ds.all (ds'.contains ·) = true) : KeptBut ds' s t.g :=
  fun j hj lo no => h.regs j hj lo fun m => no (List.contains_iff_mem.mp (List.all_eq_true.mp all j m))

/-- The other way: `Held` again behind a call or at the beginning of a way. -/
theorem Held.again (F K : Nat) (L : Layout) (ds : List Nat) (sp : t.sp = below s (K + F) + BitVec.ofNat 64 K) (kept : KeptBut ds s t.g)
    (saves : Saves s (K + F) (callSlots s K L) t.V) (now : Now s T (stackObj s (K + F) :: os) t.V)
    (small : L.all (fun p => decide (p.1 < 31)) = true) (low : K % 16 = 0) : Held s F K T os L ds t := by
  refine ⟨⟨?_, ?_, kept⟩, now, low⟩
  · rw [sp]; simpa only [Nat.add_zero, addr, BitVec.add_zero] using shiftBase s K F 0
  · intro r k mem
    have hr : r < 31 := of_decide_eq_true (List.all_eq_true.mp small _ mem)
    have h := saves _ (List.mem_map_of_mem (f := asSlot s K) mem)
    simp only [asSlot, dite_eq_left hr, SlotVal.bytes, SlotVal.value, shiftBase] at h
    exact ⟨by omega, hr, h.2⟩

end
end CertiFFI.Card.Entry.CallSafety.SavedRegisters
