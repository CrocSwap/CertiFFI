/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks
public import CertiFFI.Card.Walk.WordResult

/-! Save FP, LR and the incoming DIT bit in the outer 32-byte frame.
All signing inputs survive this prologue. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (dit ssbs : BitVec 1) (V : Walk.Bytes)

structure Features (s : State) : Prop where
  dit : featureAt s.regs .FEAT_DIT = true
  ssbs : featureAt s.regs .FEAT_SSBS = true
  sb : featureAt s.regs .FEAT_SB = true

def slot (d : BitVec 1) := 0#39 +++ d +++ 0#24

def save (p : BitVec 64) (fp lr : BitVec 64) (d : BitVec 1) (v : Walk.Bytes) :=
  Walk.patch (Walk.patch v p 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 fp lr).extractLsb' (8*j) 8))
    (p + 16#64) 8 (fun j => (slot d).extractLsb' (8*j) 8)

theorem push : b0_sp_1 base g sp fl dit ssbs V = sp - 32#64 := by
  have off : LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = -32#64 := by decide +kernel
  rw [b0_sp_1,off,BitVec.sub_eq_add_neg]

theorem kept (j : Fin 31) (a : j.val ≠ 16) (b : j.val ≠ 29) :
    (block0_out base g sp fl dit ssbs V).g[j.val] = g[j.val] := by
  simp (disch := omega) [block0_out,b0_g_3,b0_g_2]

theorem saved :
    (block0_out base g sp fl dit ssbs V).V = save (sp - 32#64) g[29] g[30] dit V := by
  have read (r : Vector (BitVec 64) 31) (x : BitVec 5) (hx : x.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 x (IsaWitness.Release.Export.KitL1.onGpr r) = r[x.toNat] :=
    read64 r x hx
  have off : LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = -32#64 := by decide +kernel
  have reg : IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrImmU.dsz ⟨1,2,31,16⟩)
      16#5 (IsaWitness.Release.Export.KitL1.onGpr (b0_g_3 base g sp fl dit ssbs V)) = slot dit := by
    change IsaWitness.Forms.Impl.LdstKit.storeData 64 16#5 _ = _
    rw [read _ _ (by decide)]
    simp [b0_g_3,slot]
  simp (disch := decide) only [block0_out,b0_V_4,b0_V_1,baseOf,push,off,reg,read,save,
    BitVec.sub_eq_add_neg]
  <;> rfl

theorem saveFar (p fp lr : BitVec 64) (q : BitVec 64) (far : 32 ≤ (q - p).toNat) :
    save p fp lr dit V q = V q := by
  unfold save Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at far ⊢
    omega)]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
