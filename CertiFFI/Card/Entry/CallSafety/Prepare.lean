/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Assembly
public import CertiFFI.Card.Entry.AccessSpan

/-! Rebase signed row offsets on a real allocation. A stack root may be the
top of the allocation. All bounds concern the offset from its bottom. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Assembly
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Rows
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open OSWitness.Machine
set_option autoImplicit false
set_option maxHeartbeats 1200000

def shifted (s : Range.Slice) (bias : Nat) : Range.Slice :=
  { s with off := bias + s.off }

variable {P : VA → Prop} {base x : VA} {cap al i count : Nat}

/-- Normalize a reached register or effective address. The span proof at
the consumer checks the resulting unsigned offset against its allocation. -/
theorem atOffset (bias off : Nat) (d : Int) {actual : VA}
    (root : x = base + BitVec.ofNat 64 bias)
    (value : actual = x + BitVec.ofInt 64 d)
    (eq : (bias : Int) + d = ↑off) :
    actual = base + BitVec.ofNat 64 off := by
  rw [value,root,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,eq,
    BitVec.ofInt_natCast]

theorem rebase (s : Range.Slice) (bias i : Nat) (root : x = base + BitVec.ofNat 64 bias) :
    s.addr x i = (shifted s bias).addr base i := by
  simp only [Range.Slice.addr,Range.Slice.start,shifted,root,Int.add_assoc,
    BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.add_assoc]

theorem checkedSpan (s : Range.Slice) (bias width : Nat) (hi : i < count)
    (span : SpanAt P base cap al) (root : x = base + BitVec.ofNat 64 bias)
    (fit : (shifted s bias).fits cap count = true)
    (align : (shifted s bias).aligned 0 width count = true) (div : width ∣ al) :
    0 < width ∧ SpanAt P (s.addr x i) s.size width := by
  let d := shifted s bias
  have ok : d.fits cap count = true := fit
  obtain ⟨pos,mod⟩ := d.aligned_iff.mp align i hi
  have off : d.offset i % width = 0 := by
    have eq : ((d.offset i % width : Nat) : Int) = 0 := by
      rw [Int.natCast_emod,Range.Slice.offset,Int.toNat_of_nonneg (d.fits_iff.mp ok i hi).1]
      simpa only [Int.zero_add] using mod
    omega
  exact ⟨pos,span.subspan (d.offset i) (d.bound ok hi)
    ((rebase s bias i root).trans (d.address ok hi)) div (Nat.dvd_of_mod_eq_zero off)⟩

/-- Presence is needed on the live state only for readable windows. The
write grant must be supplied independently, including on in-place windows. -/
theorem window (v : CertiFFI.Card.Entry.Site) (w : Window) (bias : Nat) (hi : i < count)
    (span : SpanAt P base cap al) (root : x = base + BitVec.ofNat 64 bias)
    (fit : (shifted w.span bias).fits cap count = true)
    (align : (shifted w.span bias).aligned 0 w.align count = true) (div : w.align ∣ al)
    (normal : ∀ q, P q → NormalLeaf (seeReset v.current) q)
    (present : w.mode ≠ .write → ∀ q, P q → (el0ReadByte? (seeReset v.current) q).isSome)
    (write : w.mode ≠ .read → ∀ off m, off + m ≤ cap →
      WriteNormalOK v.env v.entry (base + BitVec.ofNat 64 off) m) :
    WindowOK v w (w.span.addr x i) := by
  obtain ⟨pos,sub⟩ := checkedSpan w.span bias w.align hi span root fit align div
  refine ⟨⟨pos,sub.aligned⟩,⟨sub.low,fun j hj => normal _ (sub.covers j hj)⟩,
    fun read j hj => present read _ (sub.covers j hj),?_⟩
  intro wr
  let d := shifted w.span bias
  have entry := write wr (d.offset i) d.size (d.bound fit hi)
  rw [rebase w.span bias i root,d.address fit hi]
  exact ⟨⟨entry.access.carry v.run.walk,entry.inW⟩,
    fun j hj => v.run.walk.normal (entry.normal j hj)⟩

theorem stack (v : CertiFFI.Card.Entry.Site) (r : Row) (slot : Nat)
    (budget : ByteBudget v.env v.entry base cap)
    (top : v.entry.regs.SP_EL0 = base + BitVec.ofNat 64 cap)
    (sp : v.current.regs.SP_EL0 = r.spAt v.entry.regs.SP_EL0)
    (eq : (cap : Int) + r.sp = ↑(16 * slot + r.depth))
    (fit : 16 * slot + r.depth ≤ cap) (div : 16 ∣ r.depth) :
    Holds v (.aligned v.current.regs.SP_EL0 16) ∧ Holds v (.frame r.depth) := by
  have atSlot : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (16 * slot + r.depth) := by
    rw [sp,Row.spAt,top,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,eq,
      BitVec.ofInt_natCast]
  refine ⟨⟨by decide,?_⟩,v.frame budget slot r.depth atSlot fit⟩
  obtain ⟨k,hk⟩ := div
  rw [atSlot,hk,← Nat.mul_add]
  exact beq_iff_eq.mp (budget.align16_at (slot + k))

end CertiFFI.Card.Entry.CallSafety.Assembly
end
