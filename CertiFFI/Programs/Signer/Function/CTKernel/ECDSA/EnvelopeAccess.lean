/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeFront
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeTail
public import CertiFFI.Card.Walk.ByteBudget

/-! The outer frame is untouched through signing and the scrub loop.
Read its saved DIT, clear the slot, then read the saved FP and LR. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Walk.CalleeFrame

variable {E : Env} {s₀ : State} {p : BitVec 64} {V : Walk.Bytes}
  {fp lr : BitVec 64} {d : BitVec 1}

def Saved (p fp lr : BitVec 64) (d : BitVec 1) (V : Walk.Bytes) : Prop :=
  ∃ U, ∀ i, i < 24 → V (p + BitVec.ofNat 64 i) =
    save p fp lr d U (p + BitVec.ofNat 64 i)

theorem readSlot (h : Saved p fp lr d V) (b : ByteBudget E s₀ p 32) :
    ReadOK s₀ V (p + 16#64) 8 (slot d) := by
  obtain ⟨U,hmem⟩ := h
  constructor
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,hmem _ (by omega)]
    unfold save Walk.patch
    rw [show (p + BitVec.ofNat 64 (16+j) - (p + 16#64)).toNat = j by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega,ite_eq_left hj]
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact b.normal _ (by omega)
  · have := b.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega

theorem readPair (h : Saved p fp lr d V) (b : ByteBudget E s₀ p 32) :
    ReadOK s₀ (erase V (p + 16#64)) p 16 (IsaWitness.Release.Export.SvebM1b.pair16 fp lr) := by
  obtain ⟨U,hmem⟩ := h
  refine ⟨?_,fun j hj => b.normal _ (by omega),Nat.le_trans (by omega) b.low⟩
  intro j hj
  have far : ¬ (p + BitVec.ofNat 64 j - (p + 16#64)).toNat < 8 := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
  unfold erase Walk.patch
  rw [ite_eq_right far,hmem _ (by omega)]
  unfold save Walk.patch
  rw [ite_eq_right far,show (p + BitVec.ofNat 64 j - p).toNat = j by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega,ite_eq_left hj]

theorem tailAccess (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (dit ssbs : BitVec 1)
    (h : Saved p fp lr d V) (b : ByteBudget E s₀ p 32) (feat : Features s₀)
    (top : sp + 4096#64 = p) :
    Block3Ok E s₀ base g sp fl dit ssbs V (slot d) fp lr := by
  have al : (p != ArmFull.Functions.Align_bits p 16) = false := by
    simpa using b.alignBits 0 (by decide)
  constructor <;> try simp only [slot,baseOf,stack,top,erased]
  · exact readSlot h b
  · exact b.align8_at 2
  · exact fun _ => al
  · exact (b.write 16 8 (by decide)).1
  · exact b.align8_at 2
  · exact fun _ => al
  · exact feat.ssbs
  · exact feat.sb
  · exact al
  · exact readPair h b

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
