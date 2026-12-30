/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Zeros.Paths
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.TransferOps
/-! zeros.c: the two loops, one inside the other, for pieces given as a list of values. Nothing here speaks of a claim. -/
noncomputable section
namespace CertiFFI.Card.Tests.Zeros
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export (KitL1.onGpr KitL1.addSubImmU KitL1.selectU)
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open CertiFFI.Card.Tests.Zeros (image initial)
open CertiFFI.Card.Tests.Zeros.Steps.zeros
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-! ## 1. Single instructions, in values -/
theorem word (d : BitVec 32) : IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := by
  rw [IsaWitness.Release.Export.KitLoad.castWidth_same]
  refine BitVec.eq_of_toNat_eq ((IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide) d).trans ?_)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := d.isLt; omega)]
theorem byte (d : BitVec 8) : IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := by
  rw [IsaWitness.Release.Export.KitLoad.castWidth_same]
  refine BitVec.eq_of_toNat_eq ((IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide) d).trans ?_)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := d.isLt; omega)]
theorem next (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) : (KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).1 = g[3] + 16#64 := Transfer.addImm g pc sp 3 3 16 (by decide)
theorem cmp53 (g : Vector (BitVec 64) 31) : (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (KitL1.onGpr g)).2 = FlagValue.arithmetic true g[3] g[5] := by
  change FlagValue.arithmetic true g[3] (g[5] <<< (0 : Nat)) = _; rw [BitVec.shiftLeft_zero]
theorem cmp14 (g : Vector (BitVec 64) 31) : (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (KitL1.onGpr g)).2 = FlagValue.arithmetic true g[4] g[1] := by
  change FlagValue.arithmetic true g[4] (g[1] <<< (0 : Nat)) = _; rw [BitVec.shiftLeft_zero]
theorem lastOf (g : Vector (BitVec 64) 31) : (AddSubShift.result false false (⟨1, 0, 1, 4, 3, 5⟩ : AddSubShift.Fields) (KitL1.onGpr g)).1 = g[3] + g[1] <<< 4 := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 3 g) (AddSubImm.opnd2 false ((IsaWitness.Release.Export.KitL1.rd64G 1 g) <<< (4 : Nat))) (AddSubImm.cin false)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_add64] <;> rfl
theorem cmpByte (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) : (KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 = FlagValue.arithmetic true (g[2].setWidth 32) 0#32 := by
  rfl
theorem count (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (d : BitVec 32) :
    KitL1.selectU true false (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)) (snapRegs pc g sp (FlagValue.arithmetic true d 0#32)) = if d = 0#32 then g[0] + 1 else g[0] := by
  rw [FlagValue.select_eq]
  exact CompareValue.cincX (d := 1#4) (CompareValue.sub_eq (w := 32) (.inl rfl) d 0#32) (by decide) g[0]
theorem set31 (g : Vector (BitVec 64) 31) (x : BitVec 64) : g.setIfInBounds 31 x = g := Vector.setIfInBounds_eq_of_size_le (i := 31) (by decide)

/-! ## 2. What the ways do to the registers -/
theorem skipA (t : StateSnap) (d : BitVec 32) : (path3.after5 image t d).g = (t.g.setIfInBounds 1 (d.setWidth 64)).setIfInBounds 3 (t.g[3] + 16#64) := by
  change ((t.g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d))).setIfInBounds 3 (KitL1.addSubImmU false _ (snapRegs _ (t.g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d))) _ 0#4)).1) = _
  rw [next, word, Vector.getElem_setIfInBounds_ne _ (by decide)]
theorem skipB (t : StateSnap) (d e : BitVec 32) : (path5.after5 image t d e).g = ((t.g.setIfInBounds 1 (d.setWidth 64)).setIfInBounds 4 (e.setWidth 64)).setIfInBounds 3 (t.g[3] + 16#64) := by
  change (((t.g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d))).setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth e))).setIfInBounds 3
    (KitL1.addSubImmU false _ (snapRegs _ ((t.g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d))).setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth e))) _ 0#4)).1) = _
  rw [next, word, word, Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide)]
theorem enter (t : StateSnap) (d e : BitVec 32) (p : BitVec 64) :
    (path6.out image t d e p).g = ((t.g.setIfInBounds 1 p).setIfInBounds 4 (p + e.setWidth 64)) := by
  have g12 : (path6.after12 image t d e p).g = ((t.g.setIfInBounds 1 (d.setWidth 64)).setIfInBounds 4 (e.setWidth 64)).setIfInBounds 1 p := by
    change ((t.g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d))).setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth e))).setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth p)) = _
    rw [word, word, Transfer.loadX]
  have v : (extendedValue false (AddSubExtend.Add.operands (⟨1, 4, 2, 0, 1, 4⟩)) (path6.after12 image t d e p).g (path6.after12 image t d e p).sp).1 = p + e.setWidth 64 := by
    refine (CertiFFI.Card.Entry.CallSafety.Claim.Memory.addUxtw _ _ 4 1 4 0 (by decide) (by decide) (by decide)).trans ?_
    show (path6.after12 image t d e p).g[1] + (((path6.after12 image t d e p).g[4]).setWidth 32).setWidth 64 <<< 0 = _
    rw [g12, BitVec.shiftLeft_zero]
    simp
  change (path6.after12 image t d e p).g.setIfInBounds 4 _ = _
  rw [v, g12]
  ext j hj
  by_cases j4 : j = 4
  · subst j4; simp
  by_cases j1 : j = 1
  · subst j1; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
theorem round (t : StateSnap) (d : BitVec 8) :
    (path7.after16 image t d).g = ((t.g.setIfInBounds 2 (d.setWidth 64)).setIfInBounds 1 (t.g[1] + 1#64)).setIfInBounds 0 (if d = 0#8 then t.g[0] + 1 else t.g[0]) := by
  have fl : (path7.after15 image t d).fl.getD 0#4 = FlagValue.arithmetic true (d.setWidth 32) 0#32 := by
    change (KitL1.addSubImmU true _ (snapRegs _ (path7.after14 image t d).g _ 0#4)).2 = _
    rw [cmpByte]
    have : (path7.after14 image t d).g[2] = d.setWidth 64 := by
      change ((t.g.setIfInBounds 2 _).setIfInBounds 1 _)[2] = _
      rw [byte]; simp
    rw [this, BitVec.setWidth_setWidth_of_le _ (by decide)]
  have z : d.setWidth 32 = 0#32 ↔ d = 0#8 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := d.isLt; omega)] at this; exact BitVec.eq_of_toNat_eq this
    · rintro rfl; rfl
  change ((path7.after15 image t d).g.setIfInBounds 0 (KitL1.selectU true false _ (snapRegs _ (path7.after15 image t d).g _ ((path7.after15 image t d).fl.getD 0#4)))) = _
  have g15 : (path7.after15 image t d).g = (t.g.setIfInBounds 2 (d.setWidth 64)).setIfInBounds 1 (t.g[1] + 1#64) := by
    change ((((t.g.setIfInBounds 2 _).setIfInBounds 1 _)).setIfInBounds 31 _) = _
    rw [set31, byte]; rfl
  rw [fl, count, g15]
  simp only [z]
  congr 1
  simp

theorem last8 (t : StateSnap) (d : BitVec 8) : (path8.after19 image t d).g = (path7.after16 image t d).g.setIfInBounds 3 (t.g[3] + 16#64) := by
  have e : (path8.after18 image t d).g = (path7.after16 image t d).g := set31 (path7.after16 image t d).g _
  change (path8.after18 image t d).g.setIfInBounds 3 (KitL1.addSubImmU false _ (snapRegs _ (path8.after18 image t d).g _ 0#4)).1 = _
  rw [next, e]
  have : (path7.after16 image t d).g[3] = t.g[3] := by rw [round]; simp
  rw [this]
theorem out8 (t : StateSnap) (d : BitVec 8) : (path8.out image t d).g = (path7.after16 image t d).g.setIfInBounds 3 (t.g[3] + 16#64) := (set31 (path8.after19 image t d).g _).trans (last8 t d)

theorem after_last (t : StateSnap) (d : BitVec 8) {x : BitVec 64} (h : t.g[3] + 16#64 = x) :
    ((path8.after19 image t d).g[3] = x ∧ (path8.after19 image t d).g[5] = t.g[5]) ∧ (path8.out image t d).g[3] = x ∧ (path8.out image t d).g[5] = t.g[5] ∧
      (path8.out image t d).g[0] = (if d = 0#8 then t.g[0] + 1 else t.g[0]) ∧ (∀ j (hj : j < 31), 6 ≤ j → (path8.out image t d).g[j] = t.g[j]) ∧ (path8.out image t d).sp = t.sp ∧ (path8.out image t d).V = t.V := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by dsimp only [path8.out, path8.after21, path8.after20, path8.after19, path8.after18, path8.after17, path8.after16, path8.after15, path8.after14], by dsimp only [path8.out, path8.after21, path8.after20, path8.after19, path8.after18, path8.after17, path8.after16, path8.after15, path8.after14]⟩) (?_ : ((path8.after19 image t d).g[3] = x ∧ (path8.after19 image t d).g[5] = t.g[5]) ∧ (path8.out image t d).g[3] = x ∧ (path8.out image t d).g[5] = t.g[5] ∧
      (path8.out image t d).g[0] = (if d = 0#8 then t.g[0] + 1 else t.g[0]) ∧ ∀ j (hj : j < 31), 6 ≤ j → (path8.out image t d).g[j] = t.g[j])
  rw [last8, out8, round, h]
  refine ⟨⟨by simp, by simp⟩, by simp, by simp, by simp, fun j hj ge => by simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]⟩

theorem guard8 (t : StateSnap) (d : BitVec 8) (v : Bool) (h : condHolds 1#4 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (KitL1.onGpr (path7.after16 image t d).g)).2 = v) :
    ∃ fl, (path8.after17 image t d).fl = some fl ∧ condHolds 1 fl = v := ⟨_, rfl, h⟩
theorem guard21 (t : StateSnap) (d : BitVec 8) (v : Bool) (h : condHolds 1#4 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (KitL1.onGpr (path8.after19 image t d).g)).2 = v) :
    ∃ fl, (path8.after20 image t d).fl = some fl ∧ condHolds 1 fl = v := ⟨_, rfl, h⟩

/-! ## 3. The memory in values, and what holds at each moment -/
/-- One piece. `buf` counts only if `kind` is 0. -/
structure Item where (ptr : BitVec 64) (len kind : BitVec 32) (buf : List (BitVec 8))
def Item.zeros (e : Item) : Nat := if e.kind = 0#32 then e.buf.count 0#8 else 0
def rest (es : List Item) (k : Nat) : Nat := ((es.drop k).map Item.zeros).sum
theorem rest_step {es : List Item} {k : Nat} (h : k < es.length) : rest es k = es[k].zeros + rest es (k + 1) := by
  unfold rest; rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]
theorem rest_end {es : List Item} {k : Nat} (h : es.length ≤ k) : rest es k = 0 := by
  unfold rest; rw [List.drop_eq_nil_of_le h]; rfl
/-- What the loops need from the caller. -/
structure Given (P : BitVec 64 → Prop) (s : State) (b : BitVec 64) (es : List Item) : Prop where
  low : b.toNat + 16 * (es.length + 1) ≤ 2^55
  ptr : ∀ i (h : i < es.length), SpanAt P (b + BitVec.ofNat 64 (16 * i + 0)) 8 8 ∧ ReadOK s (memory s) (b + BitVec.ofNat 64 (16 * i + 0)) 8 es[i].ptr
  len : ∀ i (h : i < es.length), SpanAt P (b + BitVec.ofNat 64 (16 * i + 8)) 4 4 ∧ ReadOK s (memory s) (b + BitVec.ofNat 64 (16 * i + 8)) 4 es[i].len
  kind : ∀ i (h : i < es.length), SpanAt P (b + BitVec.ofNat 64 (16 * i + 12)) 4 4 ∧ ReadOK s (memory s) (b + BitVec.ofNat 64 (16 * i + 12)) 4 es[i].kind
  size : ∀ i (h : i < es.length), es[i].kind = 0#32 → es[i].buf.length = es[i].len.toNat
  far : ∀ i (h : i < es.length), es[i].kind = 0#32 → es[i].buf ≠ [] → es[i].ptr.toNat + es[i].buf.length ≤ 2^55
  byte : ∀ i (h : i < es.length), es[i].kind = 0#32 → ∀ j (hj : j < es[i].buf.length),
    SpanAt P (es[i].ptr + BitVec.ofNat 64 j) 1 1 ∧ ReadOK s (memory s) (es[i].ptr + BitVec.ofNat 64 j) 1 es[i].buf[j]
theorem place_eq {p : BitVec 64} {c n i j : Nat} (pos : 0 < c) (low : p.toNat + c * n ≤ 2^55) (hi : i ≤ n) (hj : j ≤ n) : p + BitVec.ofNat 64 (c * i) = p + BitVec.ofNat 64 (c * j) ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have a := Nat.mul_le_mul_left c hi
  have b := Nat.mul_le_mul_left c hj
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c * i < 2^64), Nat.mod_eq_of_lt (by omega : c * j < 2^64), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact Nat.eq_of_mul_eq_mul_left pos (by omega)
/-- Nothing is written, x6 to x30 stay, x5 is the address behind the last piece, x0 the count so far. -/
structure Here (s : State) (b : BitVec 64) (n : Nat) (a : BitVec 64) (t : StateSnap) : Prop where
  sp : t.sp = s.regs.SP_EL0
  mem : t.V = memory s
  kept : ∀ j (hj : j < 31), 6 ≤ j → t.g[j] = s.regs.gpr[j]
  x0 : t.g[0] = a
  x5 : t.g[5] = b + BitVec.ofNat 64 (16 * n)
/-- From `u` on there is a run to a return with `r` in x0, and nothing else is changed. -/
def Finishes (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s : State) (r : BitVec 64) (u : State) : Prop :=
  ∃ (i k : Nat) (w : State) (out : StateSnap), Run E k u w ∧ At E (site image i) w ∧ Layout.retOK listing i = true ∧ atSnap s out w ∧ Recorded plan E P k u w ∧
    out.sp = s.regs.SP_EL0 ∧ out.V = memory s ∧ (∀ j (hj : j < 31), 6 ≤ j → out.g[j] = s.regs.gpr[j]) ∧ out.g[0] = r
def From (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s : State) (i : Nat) (t : StateSnap) (r : BitVec 64) : Prop := ∀ u, At E (site image i) u → atSnap s t u → Finishes plan E P s r u
variable {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {s : State} {b : BitVec 64} {es : List Item} {t t' : StateSnap} {i j n : Nat} {a r : BitVec 64}
theorem From.step (path : RecordedContractN plan E P n (site image i) (site image j) (atSnap s t) (atSnap s t')) (more : From plan E P s j t' r) : From plan E P s i t r := by
  intro u here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  obtain ⟨x, k, w, out, run2, a2, ret, snap2, log2, all⟩ := more v there snap'
  exact ⟨x, _, w, out, moved.append run2, a2, ret, snap2, log.append log2, all⟩
theorem From.last {m : Nat} (path : RecordedContractN plan E P n (site image i) (site image j) (atSnap s t) (atSnap s t')) (ret : Layout.retOK listing j = true) (h : Here s b m r t') : From plan E P s i t r := by
  intro u here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact ⟨j, _, v, t', moved, there, ret, snap', log, h.sp, h.mem, h.kept, h.x0⟩
theorem field (k o : Nat) {x : BitVec 64} (h : x = b + BitVec.ofNat 64 (16 * k)) (z : BitVec 64) (hz : z = BitVec.ofNat 64 o) : x + z = b + BitVec.ofNat 64 (16 * k + o) := by
  rw [h, hz, BitVec.add_assoc, ← BitVec.ofNat_add]
/-- `cmp x3, x5` behind piece `k`. -/
theorem ends (g : Given P s b es) {k : Nat} (h : k < es.length) (c : BitVec 4) (v : Bool) (cv : (c = 0#4 ∧ v = decide (k + 1 = es.length)) ∨ (c = 1#4 ∧ v = decide (k + 1 ≠ es.length))) {G : Vector (BitVec 64) 31}
    (x3 : G[3] = b + BitVec.ofNat 64 (16 * (k + 1))) (x5 : G[5] = b + BitVec.ofNat 64 (16 * es.length)) :
    condHolds c (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (KitL1.onGpr G)).2 = v := by
  have e := place_eq (p := b) (c := 16) (n := es.length + 1) (i := k + 1) (j := es.length) (by decide) g.low (by omega) (by omega)
  rw [cmp53, x3, x5]
  rcases cv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (CompareValue.sub_eq (w := 64) (.inr rfl) _ _).trans (decide_eq_decide.mpr e)
  · exact (CompareValue.sub_ne (w := 64) (.inr rfl) _ _).trans (decide_eq_decide.mpr (not_congr e))

/-! ## 4. The inner loop: the bytes of one buffer -/
/-- What the outer loop owes for the next piece, if there is one. -/
def More (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s : State) (b : BitVec 64) (es : List Item) (k : Nat) : Prop :=
  k + 1 < es.length → ∀ (t : StateSnap) (a : BitVec 64), Here s b es.length a t → t.g[3] = b + BitVec.ofNat 64 (16 * (k + 1)) → From plan E P s 8 t (a + BitVec.ofNat 64 (rest es (k + 1)))
theorem add_one (z : Prop) [Decidable z] (a : BitVec 64) (n m : Nat) (e : n = m + if z then 1 else 0) : a + BitVec.ofNat 64 n = (if z then a + 1 else a) + BitVec.ofNat 64 m := by
  subst e
  by_cases h : z
  · simp only [ite_eq_left h]; rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  · simp only [ite_eq_right h, Nat.add_zero]
theorem inner (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (g : Given P s b es) {k : Nat} (hk : k < es.length) (more : More plan E P s b es k) (zero : es[k].kind = 0#32) :
    ∀ (m j : Nat) (hj : j < es[k].buf.length) (t : StateSnap) (a : BitVec 64), j + 1 + m = es[k].buf.length → Here s b es.length a t → t.g[3] = b + BitVec.ofNat 64 (16 * k) →
      t.g[1] = es[k].ptr + BitVec.ofNat 64 j → t.g[4] = es[k].ptr + BitVec.ofNat 64 es[k].buf.length →
      From plan E P s 14 t (a + BitVec.ofNat 64 ((es[k].buf.drop j).count 0#8 + rest es (k + 1))) := by
  have far := g.far k hk zero
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro j hj t a len h x3 x1 x4
    have some_ : es[k].buf ≠ [] := by intro e; rw [e] at hj; exact absurd hj (Nat.not_lt_zero _)
    obtain ⟨span, perm⟩ := g.byte k hk zero j hj
    rw [← x1] at span perm
    rw [← h.mem] at perm
    have x1' : t.g[1] + 1#64 = es[k].ptr + BitVec.ofNat 64 (j + 1) := by rw [x1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have g16 := round t es[k].buf[j]
    have cnt : (es[k].buf.drop j).count 0#8 + rest es (k + 1) = ((es[k].buf.drop (j + 1)).count 0#8 + rest es (k + 1)) + if es[k].buf[j] = 0#8 then 1 else 0 := by
      rw [List.drop_eq_getElem_cons hj, List.count_cons]
      by_cases z : es[k].buf[j] = 0#8 <;> simp [z] <;> omega
    rw [add_one _ a _ _ cnt]
    have cmp : ∀ c v, ((c = 1#4 ∧ v = decide (j + 1 ≠ es[k].buf.length))) → condHolds c (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (KitL1.onGpr (path7.after16 image t es[k].buf[j]).g)).2 = v := by
      rintro c v ⟨rfl, rfl⟩
      have e := place_eq (p := es[k].ptr) (c := 1) (n := es[k].buf.length) (i := es[k].buf.length) (j := j + 1) (by decide) (by have := far some_; omega) (Nat.le_refl _) hj
      rw [Nat.one_mul, Nat.one_mul] at e
      rw [cmp14, g16, show (Vector.setIfInBounds (Vector.setIfInBounds (Vector.setIfInBounds t.g 2 (es[k].buf[j].setWidth 64)) 1 (t.g[1] + 1#64)) 0 (if es[k].buf[j] = 0#8 then t.g[0] + 1 else t.g[0]))[4] = t.g[4] by simp,
        show (Vector.setIfInBounds (Vector.setIfInBounds (Vector.setIfInBounds t.g 2 (es[k].buf[j].setWidth 64)) 1 (t.g[1] + 1#64)) 0 (if es[k].buf[j] = 0#8 then t.g[0] + 1 else t.g[0]))[1] = t.g[1] + 1#64 by simp, x4, x1']
      exact (CompareValue.sub_ne (w := 64) (.inr rfl) _ _).trans (decide_eq_decide.mpr (not_congr (e.trans eq_comm)))
  case zero =>
    have done : j + 1 = es[k].buf.length := by omega
    rw [List.drop_eq_nil_of_le (by omega : es[k].buf.length ≤ j + 1), List.count_nil, Nat.zero_add]
    have plus : t.g[3] + 16#64 = b + BitVec.ofNat 64 (16 * (k + 1)) := field k 16 x3 _ rfl
    obtain ⟨⟨e3, e5⟩, o3, o5, o0, ok, osp, omem⟩ := after_last t es[k].buf[j] plus
    have h' : Here s b es.length (if es[k].buf[j] = 0#8 then a + 1 else a) (path8.out image t es[k].buf[j]) :=
      ⟨osp.trans h.sp, omem.trans h.mem, fun x hx ge => (ok x hx ge).trans (h.kept x hx ge), by rw [o0, h.x0], o5.trans h.x5⟩
    have e5 := e5.trans h.x5
    have g18 := guard8 t es[k].buf[j] false (cmp 1#4 false ⟨rfl, (decide_eq_false (not_not_intro done)).symm⟩)
    by_cases last : k + 1 < es.length
    · have g21 := guard21 t es[k].buf[j] true (ends g hk 1#4 true (.inr ⟨rfl, (decide_eq_true (by omega)).symm⟩) e3 e5)
      have way := path8.body l good det s P t es[k].buf[j] span perm g18 g21
      exact From.step way (more last _ _ h' o3)
    · have g21 := guard21 t es[k].buf[j] false (ends g hk 1#4 false (.inr ⟨rfl, (decide_eq_false (by omega)).symm⟩) e3 e5)
      rw [rest_end (by omega : es.length ≤ k + 1), BitVec.add_zero]
      have way := path9.body l good det s P t es[k].buf[j] span perm g18 g21
      exact From.last way (by decide +kernel) h'
  case succ =>
    have gg : (path7.out image t es[k].buf[j]).g = (path7.after16 image t es[k].buf[j]).g := set31 _ _
    refine From.step (path7.body l good det s P t es[k].buf[j] span perm ⟨_, rfl, cmp 1#4 true ⟨rfl, by simp; omega⟩⟩) (ih (j + 1) (by omega) _ _ (by omega) ⟨h.sp, h.mem, fun x hx ge => ?_, ?_, ?_⟩ ?_ ?_ ?_)
    · rw [gg, g16]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact h.kept x hx ge
    · rw [gg, g16]; simp [h.x0]
    · rw [gg, g16]; simp [h.x5]
    · rw [gg, g16]; simp [x3]
    · rw [gg, g16]; simp [x1']
    · rw [gg, g16]; simp [x4]

/-! ## 5. The outer loop: one piece after the other -/
theorem outer (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (g : Given P s b es) :
    ∀ (m k : Nat) (hk : k < es.length) (t : StateSnap) (a : BitVec 64), k + 1 + m = es.length → Here s b es.length a t → t.g[3] = b + BitVec.ofNat 64 (16 * k) → From plan E P s 8 t (a + BitVec.ofNat 64 (rest es k)) := by
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro k hk t a len h x3
    have more : More plan E P s b es k := fun lt t' a' h' x3' => by first | exact absurd lt (by omega) | exact ih (k + 1) lt t' a' (by omega) h' x3'
    have at12 : t.g[3] + BitVec.ofInt 64 12 = b + BitVec.ofNat 64 (16 * k + 12) := field k 12 x3 _ rfl
    have at8 : t.g[3] + BitVec.ofInt 64 8 = b + BitVec.ofNat 64 (16 * k + 8) := field k 8 x3 _ rfl
    have at0 : t.g[3] + BitVec.ofInt 64 0 = b + BitVec.ofNat 64 (16 * k + 0) := field k 0 x3 _ rfl
    have plus : t.g[3] + 16#64 = b + BitVec.ofNat 64 (16 * (k + 1)) := field k 16 x3 _ rfl
    obtain ⟨span12, perm12⟩ := g.kind k hk
    obtain ⟨span8, perm8⟩ := g.len k hk
    obtain ⟨span0, perm0⟩ := g.ptr k hk
    rw [← at12] at span12 perm12
    rw [← at8] at span8 perm8
    rw [← at0] at span0 perm0
    rw [← h.mem] at perm12 perm8 perm0
    rw [rest_step hk]
    have test9 : (!cbzIsZero 0 1 (path3.after8 image t es[k].kind).g) = decide (es[k].kind ≠ 0#32) := by
      have v : (path3.after8 image t es[k].kind).g[1] = es[k].kind.setWidth 64 := by
        change (t.g.setIfInBounds 1 _)[1] = _
        rw [word]; simp
      refine (CompareValue.cbnzW _ 1 (by decide) v).trans ?_
      rw [Claim.Memory.narrow32]
    by_cases kind : es[k].kind = 0#32
    · rw [show es[k].zeros = es[k].buf.count 0#8 from ite_eq_left kind]
      have size := g.size k hk kind
      have guard9 : (!cbzIsZero 0 1 (path3.after8 image t es[k].kind).g) = false := test9.trans (by simp [kind])
      have test11 : cbzIsZero 0 4 (path5.after10 image t es[k].kind es[k].len).g = decide (es[k].len = 0#32) := by
        have v : (path5.after10 image t es[k].kind es[k].len).g[4] = es[k].len.setWidth 64 := by
          change ((t.g.setIfInBounds 1 _).setIfInBounds 4 _)[4] = _
          rw [word es[k].len]; simp
        refine (CompareValue.cbzW _ 4 (by decide) v).trans ?_
        rw [Claim.Memory.narrow32]
      have b3 : baseOf (path5.after9 image t es[k].kind).g (path5.after9 image t es[k].kind).sp 3 = t.g[3] := by
        change (t.g.setIfInBounds 1 _)[3] = _; simp
      by_cases none : es[k].len = 0#32
      · -- a buffer of 0 bytes: its pointer is not looked at
        have nil : es[k].buf = [] := List.length_eq_zero_iff.mp (by rw [size, none]; rfl)
        rw [nil, List.count_nil, Nat.zero_add]
        have g5 := skipB t es[k].kind es[k].len
        rw [plus] at g5
        have e3 : (path5.after5 image t es[k].kind es[k].len).g[3] = b + BitVec.ofNat 64 (16 * (k + 1)) := by rw [g5]; simp
        have e5 : (path5.after5 image t es[k].kind es[k].len).g[5] = b + BitVec.ofNat 64 (16 * es.length) := by rw [g5]; simp [h.x5]
        have gg : (path5.out image t es[k].kind es[k].len).g = _ := (set31 (path5.after5 image t es[k].kind es[k].len).g _).trans g5
        have h' : Here s b es.length a (path5.out image t es[k].kind es[k].len) := by
          refine ⟨h.sp, h.mem, fun x hx ge => ?_, ?_, ?_⟩
          · rw [gg]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact h.kept x hx ge
          · rw [gg]; simp [h.x0]
          · rw [gg]; simp [h.x5]
        by_cases last : k + 1 < es.length
        · exact From.step (path5.body l good det s P t _ _ span12 perm12 guard9 (by rw [b3]; exact span8) (by rw [b3]; exact perm8) (test11.trans (by simp [none])) ⟨_, rfl, ends g hk 0#4 false (.inl ⟨rfl, by simp; omega⟩) e3 e5⟩)
            (more last _ _ h' (by rw [gg]; simp))
        · rw [rest_end (by omega : es.length ≤ k + 1), BitVec.add_zero]
          exact From.last (path4.body l good det s P t _ _ span12 perm12 guard9 (by rw [show baseOf (path4.after9 image t es[k].kind).g (path4.after9 image t es[k].kind).sp 3 = t.g[3] from b3]; exact span8) (by rw [show baseOf (path4.after9 image t es[k].kind).g (path4.after9 image t es[k].kind).sp 3 = t.g[3] from b3]; exact perm8) (test11.trans (by simp [none])) ⟨_, rfl, ends g hk 0#4 true (.inl ⟨rfl, by simp; omega⟩) e3 e5⟩) (by decide +kernel) h'
      · have pos : 0 < es[k].buf.length := by
          rw [size]; exact Nat.pos_of_ne_zero fun z => none (BitVec.eq_of_toNat_eq z)
        have b3' : baseOf (path6.after11 image t es[k].kind es[k].len).g (path6.after11 image t es[k].kind es[k].len).sp 3 = t.g[3] := by
          change ((t.g.setIfInBounds 1 _).setIfInBounds 4 _)[3] = _; simp
        have gg := enter t es[k].kind es[k].len es[k].ptr
        refine From.step (path6.body l good det s P t _ _ es[k].ptr span12 perm12 guard9 (by rw [show baseOf (path6.after9 image t es[k].kind).g (path6.after9 image t es[k].kind).sp 3 = t.g[3] from b3]; exact span8) (by rw [show baseOf (path6.after9 image t es[k].kind).g (path6.after9 image t es[k].kind).sp 3 = t.g[3] from b3]; exact perm8) (test11.trans (by simp [none])) (by rw [b3']; exact span0) (by rw [b3']; exact perm0)) ?_
        refine inner l good det g hk more kind (es[k].buf.length - 1) 0 pos _ a (by omega) ⟨h.sp, h.mem, fun x hx ge => ?_, ?_, ?_⟩ ?_ ?_ ?_
        · rw [gg]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact h.kept x hx ge
        · rw [gg]; simp [h.x0]
        · rw [gg]; simp [h.x5]
        · rw [gg]; simp [x3]
        · rw [gg]; simp
        · rw [gg, size]; simp [BitVec.ofNat_toNat]
    · -- another kind: neither `len` nor the pointer is looked at
      rw [show es[k].zeros = 0 from ite_eq_right kind, Nat.zero_add]
      have guard9 : (!cbzIsZero 0 1 (path3.after8 image t es[k].kind).g) = true := test9.trans (by simp [kind])
      have g5 := skipA t es[k].kind
      rw [plus] at g5
      have e3 : (path3.after5 image t es[k].kind).g[3] = b + BitVec.ofNat 64 (16 * (k + 1)) := by rw [g5]; simp
      have e5 : (path3.after5 image t es[k].kind).g[5] = b + BitVec.ofNat 64 (16 * es.length) := by rw [g5]; simp [h.x5]
      have gg : (path3.out image t es[k].kind).g = _ := (set31 (path3.after5 image t es[k].kind).g _).trans g5
      have h' : Here s b es.length a (path3.out image t es[k].kind) := by
        refine ⟨h.sp, h.mem, fun x hx ge => ?_, ?_, ?_⟩
        · rw [gg]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact h.kept x hx ge
        · rw [gg]; simp [h.x0]
        · rw [gg]; simp [h.x5]
      by_cases last : k + 1 < es.length
      · exact From.step (path3.body l good det s P t _ span12 perm12 guard9 ⟨_, rfl, ends g hk 0#4 false (.inl ⟨rfl, by simp; omega⟩) e3 e5⟩) (more last _ _ h' (by rw [gg]; simp))
      · rw [rest_end (by omega : es.length ≤ k + 1), BitVec.add_zero]
        exact From.last (path2.body l good det s P t _ span12 perm12 guard9 ⟨_, rfl, ends g hk 0#4 true (.inl ⟨rfl, by simp; omega⟩) e3 e5⟩) (by decide +kernel) h'

/-- From the entry. For 0 pieces `p` may be anything. -/
theorem from_entry (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (x1 : s.regs.gpr[1] = BitVec.ofNat 64 es.length) (small : es.length < 2^60) (g : 0 < es.length → Given P s s.regs.gpr[0] es) :
    From plan E P s 0 (initial s) (BitVec.ofNat 64 (rest es 0)) := by
  have test : cbzIsZero 1 1 (initial s).g = decide (BitVec.ofNat 64 es.length = 0#64) := CompareValue.cbzX _ 1 (by decide) x1
  by_cases none : es.length = 0
  · rw [rest_end (by omega)]
    have gg : (path0.out image (initial s)).g = s.regs.gpr.setIfInBounds 0 0#64 := congrArg (fun z => s.regs.gpr.setIfInBounds 0 z) (Transfer.zeroX _ 0)
    intro u here snap
    obtain ⟨v, moved, there, snap', log⟩ := path0.body l good det s P (initial s) (test.trans (by simp [none])) u here snap
    exact ⟨24, _, v, _, moved, there, by decide +kernel, snap', log, rfl, rfl, fun x hx ge => by rw [gg]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne], by rw [gg]; simp⟩
  · have pos : 0 < es.length := by omega
    have big : BitVec.ofNat 64 es.length ≠ 0#64 := fun z => none (by have := congrArg BitVec.toNat z; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
    have gg : (path1.out image (initial s)).g = ((s.regs.gpr.setIfInBounds 3 s.regs.gpr[0]).setIfInBounds 0 0#64).setIfInBounds 5 (s.regs.gpr[0] + BitVec.ofNat 64 (16 * es.length)) := by
      change ((s.regs.gpr.setIfInBounds 3 _).setIfInBounds 0 _).setIfInBounds 5 _ = _
      rw [lastOf]
      have c : (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)) (KitL1.onGpr (path1.after0 image (initial s)).g)).1 = s.regs.gpr[0] := Transfer.copyX _ 0 3 (by decide)
      rw [c, Transfer.zeroX]
      congr 1
      have e3 : ((s.regs.gpr.setIfInBounds 3 s.regs.gpr[0]).setIfInBounds 0 0#64)[3] = s.regs.gpr[0] := by simp
      have e1 : ((s.regs.gpr.setIfInBounds 3 s.regs.gpr[0]).setIfInBounds 0 0#64)[1] = s.regs.gpr[1] := by simp
      show (path1.after2 image (initial s)).g[3] + (path1.after2 image (initial s)).g[1] <<< 4 = _
      rw [show (path1.after2 image (initial s)).g = (s.regs.gpr.setIfInBounds 3 s.regs.gpr[0]).setIfInBounds 0 0#64 by
        change (s.regs.gpr.setIfInBounds 3 _).setIfInBounds 0 _ = _; rw [c, Transfer.zeroX], e3, e1, x1]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : es.length < 2^64), Nat.shiftLeft_eq, Nat.mul_comm]
    refine From.step (path1.body l good det s P (initial s) (test.trans (decide_eq_false big))) ?_
    have := outer l good det (g pos) (es.length - 1) 0 pos (path1.out image (initial s)) 0#64 (by omega) ⟨rfl, rfl, fun x hx ge => by rw [gg]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne], by rw [gg]; simp, by rw [gg]; simp⟩ (by rw [gg]; simp)
    rwa [BitVec.zero_add] at this
#print axioms from_entry
end CertiFFI.Card.Tests.Zeros
end
