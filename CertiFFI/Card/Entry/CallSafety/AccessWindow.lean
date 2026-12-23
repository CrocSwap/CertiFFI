/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Access
public import CertiFFI.Card.Entry.CallSafety.Range
public import CertiFFI.Card.Entry.CallSafety.Versions

/-! Restrict the grant at a reached state to a moving byte window.
Reads still require the current bytes. Each write retains its alias and
tag obligations. Physical charts shift by byte index across page boundaries. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Access
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {E : Env} {s : State} {b : BitVec 64} {n count i : Nat} {pa : Nat → Nat}

theorem Normal.sub (h : Normal s b n) (off len : Nat) (fit : off + len ≤ n) :
    Normal s (b + BitVec.ofNat 64 off) len := by
  constructor
  · have := h.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.normal _ (by omega)

theorem ReadGrant.sub (h : ReadGrant s b n) (off len : Nat) (fit : off + len ≤ n) :
    ReadGrant s (b + BitVec.ofNat 64 off) len := by
  refine ⟨h.toNormal.sub off len fit, ?_⟩
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.present _ (by omega)

theorem WriteGrant.sub (h : WriteGrant E s b n) (off len : Nat) (fit : off + len ≤ n) :
    WriteGrant E s (b + BitVec.ofNat 64 off) len := by
  refine ⟨h.toNormal.sub off len fit, ?_, fun q hq => h.inW q (CalleeFrame.inFoot_sub_window fit hq)⟩
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.byte _ (by omega)

theorem ReadGrant.slice (h : ReadGrant s b n) (r : Range.Slice)
    (fit : r.fits n count = true) (hi : i < count) : ReadGrant s (r.addr b i) r.size := by
  rw [r.address fit hi]
  exact h.sub _ _ (r.bound fit hi)

theorem WriteGrant.slice (h : WriteGrant E s b n) (r : Range.Slice)
    (fit : r.fits n count = true) (hi : i < count) : WriteGrant E s (r.addr b i) r.size := by
  rw [r.address fit hi]
  exact h.sub _ _ (r.bound fit hi)

theorem ReadMap.slice (h : ReadMap s b n pa) (r : Range.Slice)
    (fit : r.fits n count = true) (hi : i < count) :
    ReadMap s (r.addr b i) r.size (fun j => pa (r.offset i + j)) := by
  intro j hj
  have := r.bound fit hi
  rw [r.address fit hi, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem WriteMap.slice (h : WriteMap s b n pa) (r : Range.Slice)
    (fit : r.fits n count = true) (hi : i < count) :
    WriteMap s (r.addr b i) r.size (fun j => pa (r.offset i + j)) := by
  intro j hj
  have := r.bound fit hi
  rw [r.address fit hi, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem ReadGrant.readOK (h : ReadGrant s b n) {V : Bytes} {d : BitVec (n * 8)}
    (bytes : Versions.wordView V b n d) : ReadOK s V b n d :=
  ⟨bytes, h.normal, h.low⟩

theorem WriteGrant.ofByteBudget (h : CalleeFrame.ByteBudget E s b n) : WriteGrant E s b n :=
  ⟨⟨h.low, h.normal⟩, h.byte, h.inW⟩

theorem WriteGrant.writeNormalOK (h : WriteGrant E s b n) : WriteNormalOK E s b n :=
  ⟨⟨StoreAccess.ofBytes h.low h.byte, h.inW⟩, h.normal⟩

end CertiFFI.Card.Entry.CallSafety.Access
end
