/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopWindow

/-! Slice a pair into ordered component accesses. The recorded site still
covers both components. The grants here describe the incoming state only. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.LoopWindow
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep IsaWitness.Std
set_option autoImplicit false

variable {P : BitVec 64 → Prop} {b : BitVec 64} {cap count align i n : Nat}
  {r : Range.Slice} {s : State} {E : Env}

theorem pairSpan (w : LoopWindow P b cap count align r) (hi : i < count)
    (size : r.size = n + n) (div : align ∣ n) :
    SpanAt P (r.addr b i) r.size align ∧ SpanAt P (r.addr b i) n align ∧
      SpanAt P (r.addr b i + BitVec.ofNat 64 n) n align := by
  have h := w.span hi
  refine ⟨h,h.narrow 0 (by omega) (by simp) h.aligned,h.narrow n (by omega) rfl ?_⟩
  have low := h.low
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt (show (r.addr b i).toNat + n < 2^64 by omega)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.aligned) div)

theorem pairRead (w : LoopWindow P b cap count align r) (hi : i < count)
    (size : r.size = n + n) (grant : Access.ReadGrant s b cap)
    {V : Bytes} {d : BitVec (r.size * 8)} (bytes : Versions.wordView V (r.addr b i) r.size d) :
    ReadOK s V (r.addr b i) r.size d ∧
    ReadOK s V (r.addr b i) n (d.extractLsb' 0 (n*8)) ∧
    ReadOK s V (r.addr b i + BitVec.ofNat 64 n) n (d.extractLsb' (8*n) (n*8)) := by
  have g := grant.slice r w.fits hi
  have fit : 0 + n ≤ r.size := by omega
  refine ⟨g.readOK bytes,?_,(g.sub n n (by omega)).readOK (bytes.lane n n (by omega))⟩
  simpa using (g.sub 0 n fit).readOK (bytes.lane 0 n fit)

theorem pairWrite (w : LoopWindow P b cap count align r) (hi : i < count)
    (size : r.size = n + n) (grant : Access.WriteGrant E s b cap) :
    WriteNormalOK E s (r.addr b i) r.size ∧ WriteNormalOK E s (r.addr b i) n ∧
    WriteNormalOK E s (r.addr b i + BitVec.ofNat 64 n) n := by
  have g := grant.slice r w.fits hi
  refine ⟨g.writeNormalOK,?_,(g.sub n n (by omega)).writeNormalOK⟩
  simpa using (g.sub 0 n (by omega)).writeNormalOK

end CertiFFI.Card.Entry.CallSafety.LoopWindow
end
