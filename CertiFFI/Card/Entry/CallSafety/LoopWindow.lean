/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.AccessWindow
public import CertiFFI.Card.Interrupt.SpanAt

/-! A layout bounds the affine accesses of a loop independently of the
path reaching them. Permissions and current contents are supplied only at
the use. Alignment is per lane, not necessarily the span size. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep IsaWitness.Std

structure LoopWindow (P : BitVec 64 → Prop) (b : BitVec 64)
    (cap count align : Nat) (r : Range.Slice) : Prop where
  low : b.toNat + cap ≤ 2^55
  covers : ∀ j < cap, P (b + BitVec.ofNat 64 j)
  fits : r.fits cap count = true
  aligned : r.aligned b.toNat align count = true

namespace LoopWindow
set_option autoImplicit false
variable {P : BitVec 64 → Prop} {b : BitVec 64} {cap count align i : Nat}
  {r : Range.Slice} {s : State} {E : Env}

theorem span (w : LoopWindow P b cap count align r) (hi : i < count) :
    SpanAt P (r.addr b i) r.size align := by
  have bound := r.bound w.fits hi
  have low := w.low
  have al := r.alignment w.fits hi (base := b) (by omega) w.aligned
  have whole : SpanAt P b cap 1 := ⟨low, Nat.mod_one _, w.covers⟩
  exact whole.narrow (r.offset i) bound (r.address w.fits hi) al.2

theorem read (w : LoopWindow P b cap count align r) (hi : i < count)
    (grant : Access.ReadGrant s b cap) {V : Bytes} {d : BitVec (r.size * 8)}
    (bytes : Versions.wordView V (r.addr b i) r.size d) :
    SpanAt P (r.addr b i) r.size align ∧ ReadOK s V (r.addr b i) r.size d :=
  ⟨w.span hi, (grant.slice r w.fits hi).readOK bytes⟩

theorem write (w : LoopWindow P b cap count align r) (hi : i < count)
    (grant : Access.WriteGrant E s b cap) :
    SpanAt P (r.addr b i) r.size align ∧ WriteNormalOK E s (r.addr b i) r.size :=
  ⟨w.span hi, (grant.slice r w.fits hi).writeNormalOK⟩

/-- The address supplied by the reached instruction is a separate obligation.
The displacement is signed, so this covers cursors pointing inside a record. -/
theorem address {cur off : BitVec 64} {bias stride delta : Int}
    (cursor : cur = b + BitVec.ofInt 64 (bias + stride * i))
    (disp : off = BitVec.ofInt 64 delta) (base : bias + delta = r.off)
    (step : stride = r.stride) : cur + off = r.addr b i := by
  rw [cursor,disp,BitVec.add_assoc,← BitVec.ofInt_add,step]
  unfold Range.Slice.addr Range.Slice.start
  rw [show bias + r.stride * i + delta = r.off + r.stride * i by omega]

end LoopWindow
end CertiFFI.Card.Entry.CallSafety
end
