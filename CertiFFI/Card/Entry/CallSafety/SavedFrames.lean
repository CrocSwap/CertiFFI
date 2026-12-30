/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.SavedRegisters
/-! Frames that `SavedRegisters` alone doesn't cover: a function that begins with `sub sp`, one that lowers the stack pointer in two steps, and own values of 4 or 8 bytes in the frame, also across a call.
  `Held.sub`, `Held.add`       the frame begins with `sub sp` and ends with `add sp`
  `Held.down`, `Held.up`       a second step down, and back
  `Left.write`                 an instruction behind the end of the frame
  `WithLocals`                 `Held` with values of the function's own: `putW`, `putX`, `getW`, `getX`, `getWord`, `mixed`
  `WithLocals.saves`, `.again` a call in between
Not here: d8 to d15 in the frame. The snapshots of these rules say nothing about vector registers. -/
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export IsaWitness.Std
open IsaWitness.Release.Export.KitStp (stpLE)
namespace CertiFFI.Card.Entry.CallSafety.SavedRegisters
open Claim Claim.Memory
set_option autoImplicit false
noncomputable section
variable {s : State} {F K G k al : Nat} {L : Layout} {ds : List Nat} {E : Env}
  {T : List Area} {os : List Obj} {t u : StateSnap} {f : StateSnap → StateSnap} {D : Slots}

/-- `sub sp, sp, #F` as the first instruction: a frame of `F` bytes in which nothing is saved yet. `K`: what the called functions need below it. -/
theorem Held.sub (F K : Nat)
    (now : Now s T (stackObj s (K + F) :: os) t.V) (u : StateSnap)
    (g : KeptBut [] s t.g) (sp : t.sp = s.regs.SP_EL0) (low : K % 16 = 0)
    (step : ∀ a, f a = ⟨a.g, a.sp - BitVec.ofNat 64 F, a.fl, a.V⟩) (is : u = f t) :
    Held s F K T os [] [] u := by
  rw [is, step]
  exact ⟨⟨by dsimp; rw [sp]; rfl, (fun _ _ m => nomatch m), g⟩, now, low⟩

/-- `add sp, sp, #F`: the whole frame is given back. -/
theorem Held.add (h : Held s F K T os L ds t) (u : StateSnap)
    (step : ∀ a, f a = ⟨a.g, a.sp + BitVec.ofNat 64 F, a.fl, a.V⟩) (is : u = f t) :
    Left s ds u ∧ Now s T (stackObj s (K + F) :: os) u.V := by
  rw [is, step]
  exact ⟨h.finish _ rfl rfl, h.now⟩

/-- An instruction behind that which writes register `r`, such as the one that computes the result. -/
theorem Left.write (h : Left s ds t) (r : Nat) (u : StateSnap) {v : StateSnap → BitVec 64}
    (step : ∀ a, f a = ⟨a.g.setIfInBounds r (v a), a.sp, a.fl, a.V⟩) (is : u = f t) :
    Left s (mark r ds) u ∧ u.V = t.V := by
  have z : Frame s 0 [] ds t := ⟨by simpa [below] using h.sp, (fun _ _ m => nomatch m), h.regs⟩
  have w := z.write r u (is.trans (step t))
  exact ⟨⟨by rw [is, step]; exact h.sp, w.regs⟩, by rw [is, step]⟩

/-- The slots of a frame, counted from a stack pointer that is `G` lower. -/
def raised (G : Nat) (L : Layout) : Layout := L.map fun p => (p.1, G + p.2)

/-- `sub sp, sp, #G` in a frame that is there already: it grows downwards, and the slots move up by `G`. -/
theorem Held.down (F K G : Nat) (h : Held s F (K + G) T os L ds t) (u : StateSnap)
    (low : K % 16 = 0) (step : ∀ a, f a = ⟨a.g, a.sp - BitVec.ofNat 64 G, a.fl, a.V⟩)
    (is : u = f t) : Held s (G + F) K T os (raised G L) ds u := by
  rw [is, step]
  refine ⟨⟨?_, ?_, h.regs⟩, ?_, low⟩
  · dsimp only
    rw [h.sp, below, below, BitVec.sub_sub, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 F)]
  · intro r j m
    obtain ⟨⟨r',k⟩, mem, eq⟩ := List.mem_map.mp m
    cases eq
    obtain ⟨fit, hr, val⟩ := h.slots _ _ mem
    refine ⟨by omega, hr, ?_⟩
    unfold addr
    rw [shiftBase]
    exact val
  · rw [← Nat.add_assoc]
    exact h.now

/-- `add sp, sp, #G` for the lower part of a frame. `upper`: the slots that are still needed, counted as before `Held.down`. -/
theorem Held.up (F K G : Nat) (h : Held s (G + F) K T os L ds t) (upper : Layout) (u : StateSnap)
    (present : raised G upper ⊆ L) (whole : G % 16 = 0)
    (step : ∀ a, f a = ⟨a.g, a.sp + BitVec.ofNat 64 G, a.fl, a.V⟩) (is : u = f t) :
    Held s F (K + G) T os upper ds u := by
  rw [is, step]
  refine ⟨⟨?_, ?_, h.regs⟩, ?_, by have := h.low; omega⟩
  · dsimp only
    rw [h.sp]
    simpa only [Nat.add_zero, addr, BitVec.add_zero] using shiftBase s G F 0
  · intro r j m
    obtain ⟨fit, hr, val⟩ := h.slots r (G+j) (present (List.mem_map_of_mem (f := fun p : Nat × Nat => (p.1,G+p.2)) m))
    unfold addr at val
    rw [shiftBase] at val
    exact ⟨by omega, hr, val⟩
  · rw [Nat.add_assoc]
    exact h.now

/-- Values of the function's own in its frame. Counted from the stack pointer in the rules, from the end of the lent stack in `Saves`. -/
def locals (K : Nat) (D : Slots) : Slots := D.map fun p => (K + p.1, p.2)

/-- `Held`, and `D`: which value of 4 or 8 bytes stands at which place of the frame. -/
structure WithLocals (s : State) (F K : Nat) (T : List Area) (os : List Obj)
    (L : Layout) (ds : List Nat) (D : Slots) (t : StateSnap) : Prop where
  base : Held s F K T os L ds t
  data : Saves s (K + F) (locals K D) t.V

/-- No value yet. -/
theorem Held.empty (h : Held s F K T os L ds t) : WithLocals s F K T os L ds [] t :=
  ⟨h, Saves.none _ _ _⟩

/-- What a call must leave alone: the values and the saved registers. -/
theorem WithLocals.saves (h : WithLocals s F K T os L ds D t) :
    Saves s (K + F) (locals K D ++ callSlots s K L) t.V := by
  intro p m
  rcases List.mem_append.mp m with a | a
  · exact h.data p a
  · exact h.base.saves p a

/-- Behind a call: the same frame with the same values. -/
theorem WithLocals.again (F K : Nat) (L : Layout) (ds : List Nat) (D : Slots)
    (sp : t.sp = below s (K + F) + BitVec.ofNat 64 K) (kept : KeptBut ds s t.g)
    (saves : Saves s (K + F) (locals K D ++ callSlots s K L) t.V)
    (now : Now s T (stackObj s (K + F) :: os) t.V)
    (small : L.all (fun p => decide (p.1 < 31)) = true) (low : K % 16 = 0) :
    WithLocals s F K T os L ds D t :=
  ⟨Held.again F K L ds sp kept (fun p m => saves p (List.mem_append.mpr (.inr m))) now small low,
   fun p m => saves p (List.mem_append.mpr (.inl m))⟩

private theorem boundF (room : StackGiven (K + F) E s) : F ≤ 2^55 :=
  Nat.le_trans (Nat.le_add_left F K) (Nat.le_trans room.room room.low)

private theorem alignedAt (low : K % 16 = 0) (lane : k % al = 0) (unit : 16 % al = 0) : (K + k) % al = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero unit)
    (Nat.dvd_of_mod_eq_zero low)) (Nat.dvd_of_mod_eq_zero lane))

/-- `str w, [sp, #k]`. `free`, `away`: no saved register and no other value stands there. -/
theorem WithLocals.putW {v : StateSnap → BitVec 32} (h : WithLocals s F K T os L ds D t)
    (room : StackGiven (K + F) E s) (k : Nat) (x : BitVec 32) (u : StateSnap)
    (fit : k + 4 ≤ F) (lane : k % 4 = 0) (free : Free L k 4 = true)
    (away : SlotFree (locals K D) (K+k) 4)
    (step : ∀ a, f a = ⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofNat 64 k) 4
      (fun i => (v a).extractLsb' (8 * i) 8)⟩) (is : u = f t) (value : v t = x) :
    (SpanAt (InAreas T) (addr t.sp k) 4 4 ∧ WriteNormalOK E s (addr t.sp k) 4 ∧ stackOK t.sp 31) ∧
    WithLocals s F K T os L ds ((k, .w x) :: D) u := by
  have a := Now.pushW h.base.now room h.data (h.base.place K k) (by omega)
    (alignedAt h.base.low lane rfl) away value
  rw [is, step]
  refine ⟨⟨a.1, a.2.1, h.base.aligned room h.base.low⟩,
    ⟨⟨h.base.sp, ?_, h.base.regs⟩, a.2.2.1, h.base.low⟩, a.2.2.2⟩
  dsimp only
  rw [h.base.sp]
  exact h.base.slots.afterPatch (boundF room) fit free _

/-- `ldr w, [sp, #k]`: value number `i` of `D`, at its place and with its width. -/
theorem WithLocals.getW (h : WithLocals s F K T os L ds D t)
    (room : StackGiven (K + F) E s) (r k i : Nat) (x : BitVec 32) (u : StateSnap)
    (lane : k % 4 = 0) (there : (locals K D)[i]? = some (K+k, .w x))
    (step : ∀ a, f a = ⟨a.g.setIfInBounds r (x.setWidth 64), a.sp, a.fl, a.V⟩) (is : u = f t) :
    (SpanAt (InAreas T) (addr t.sp k) 4 4 ∧ ReadOK s t.V (addr t.sp k) 4 x ∧ stackOK t.sp 31) ∧
    WithLocals s F K T os L (mark r ds) D u := by
  have a := Now.popW h.base.now room h.data (h.base.place K k) (alignedAt h.base.low lane rfl) i there
  exact ⟨⟨a.1, a.2, h.base.aligned room h.base.low⟩,
    h.base.write r u (v := fun _ => (x.setWidth 64)) step is, by rw [is, step]; exact h.data⟩

/-- `str x, [sp, #k]`. -/
theorem WithLocals.putX {v : StateSnap → BitVec 64} (h : WithLocals s F K T os L ds D t)
    (room : StackGiven (K + F) E s) (k : Nat) (x : BitVec 64) (u : StateSnap)
    (fit : k + 8 ≤ F) (lane : k % 8 = 0) (free : Free L k 8 = true)
    (away : SlotFree (locals K D) (K+k) 8)
    (step : ∀ a, f a = ⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofNat 64 k) 8
      (fun i => (v a).extractLsb' (8 * i) 8)⟩) (is : u = f t) (value : v t = x) :
    (SpanAt (InAreas T) (addr t.sp k) 8 8 ∧ WriteNormalOK E s (addr t.sp k) 8 ∧ stackOK t.sp 31) ∧
    WithLocals s F K T os L ds ((k, .x x) :: D) u := by
  have a := Now.push h.base.now room h.data (h.base.place K k) (by omega)
    (alignedAt h.base.low lane rfl) away value
  rw [is, step]
  refine ⟨⟨a.1, a.2.1, h.base.aligned room h.base.low⟩,
    ⟨⟨h.base.sp, ?_, h.base.regs⟩, a.2.2.1, h.base.low⟩, a.2.2.2⟩
  dsimp only
  rw [h.base.sp]
  exact h.base.slots.afterPatch (boundF room) fit free _

/-- `ldr x, [sp, #k]`. -/
theorem WithLocals.getX (h : WithLocals s F K T os L ds D t)
    (room : StackGiven (K + F) E s) (r k i : Nat) (x : BitVec 64) (u : StateSnap)
    (lane : k % 8 = 0) (there : (locals K D)[i]? = some (K+k, .x x))
    (step : ∀ a, f a = ⟨a.g.setIfInBounds r x, a.sp, a.fl, a.V⟩) (is : u = f t) :
    (SpanAt (InAreas T) (addr t.sp k) 8 8 ∧ ReadOK s t.V (addr t.sp k) 8 x ∧ stackOK t.sp 31) ∧
    WithLocals s F K T os L (mark r ds) D u := by
  have a := Now.pop h.base.now room h.data (h.base.place K k) (alignedAt h.base.low lane rfl) i there
  exact ⟨⟨a.1, a.2, h.base.aligned room h.base.low⟩,
    h.base.write r u (v := fun _ => x) step is, by rw [is, step]; exact h.data⟩

/-- For a load whose width is a number of bytes, 4 or 8. -/
def wordSlot (n : Nat) (x : BitVec (n * 8)) : SlotVal :=
  if n = 4 then .w (x.setWidth 32) else .x (x.setWidth 64)

/-- `getW` and `getX` in one, for the text that `plain` writes. -/
theorem WithLocals.getWord (h : WithLocals s F K T os L ds D t)
    (room : StackGiven (K + F) E s) (r k i n : Nat) (x : BitVec (n * 8)) (u : StateSnap)
    (size : n = 4 ∨ n = 8) (lane : k % n = 0)
    (there : (locals K D)[i]? = some (K+k, wordSlot n x))
    (step : ∀ a, f a = ⟨a.g.setIfInBounds r (x.setWidth 64), a.sp, a.fl, a.V⟩) (is : u = f t) :
    (SpanAt (InAreas T) (addr t.sp k) n n ∧ ReadOK s t.V (addr t.sp k) n x ∧ stackOK t.sp 31) ∧
    WithLocals s F K T os L (mark r ds) D u := by
  rcases size with rfl | rfl
  · have e : x.setWidth 32 = x := BitVec.setWidth_eq x
    simp only [wordSlot, e] at there
    exact h.getW room r k i x u lane there step is
  · have e : x.setWidth 64 = x := BitVec.setWidth_eq x
    simp only [wordSlot, ite_eq_right (by decide : ¬ 8 = 4), e] at there
    simp only [e] at step
    exact h.getX room r k i x u lane there step is

/-- `stp xR, xV, [sp, #k]`: a register to be saved, and beside it any value of the function's own, 0 included. -/
theorem WithLocals.mixed {v w : StateSnap → BitVec 64} (h : WithLocals s F K T os L ds D t)
    (room : StackGiven (K + F) E s) (r k : Nat) (u : StateSnap) (src : Source ds r)
    (fit : k + 16 ≤ F) (lane : k % al = 0) (unit : 16 % al = 0)
    (free : Free L k 16 = true) (away : SlotFree (locals K D) (K+k) 16)
    (step : ∀ a, f a = ⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofNat 64 k) 16
      (fun i => (stpLE (v a) (w a)).extractLsb' (8 * i) 8)⟩) (is : u = f t)
    (left : ∀ a, v a = a.g[r]'src.1 := by exact fun _ => rfl) :
    (SpanAt (InAreas T) (addr t.sp k) 16 al ∧ WriteNormalOK E s (addr t.sp k) 16 ∧ stackOK t.sp 31) ∧
    WithLocals s F K T os ((r,k) :: L) ds ((k+8, .x (w t)) :: D) u := by
  have a := Now.pushTwo h.base.now room h.data (h.base.place K k) (k' := K+(k+8))
    (Nat.add_assoc _ _ _).symm (by omega) (alignedAt h.base.low lane unit) unit away
    (d := stpLE (v t) (w t)) (IsaWitness.Release.Export.Walk.stp_pair _ _)
  rw [is, step]
  refine ⟨⟨a.1, a.2.1, h.base.aligned room h.base.low⟩,
    ⟨⟨h.base.sp, ?_, h.base.regs⟩, a.2.2.1, h.base.low⟩, fun p m => a.2.2.2 p (List.mem_cons_of_mem _ m)⟩
  dsimp only
  rw [h.base.sp, left, h.base.regs r src.1 src.2.1 src.2.2]
  apply (h.base.slots.afterPatch (boundF room) fit free _).cons (by omega) src.1
  rw [IsaWitness.Release.Export.Walk.stp_pair]
  exact (Saved.Spill.store _ _ 16 _ (by decide)).split.1

end
end CertiFFI.Card.Entry.CallSafety.SavedRegisters
