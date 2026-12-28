/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Load
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Addresses
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedTable
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyLinks

/-! The code computes the address of a table with ADRP, which clears the low twelve bits. So it finds the
table at every load address that is a multiple of the page size. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadTable
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Programs.Signer.Function.CTKernel CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.CTKernel.EC (getElem_setIfInBounds_eq getElem_setIfInBounds_eq')
open CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem clearPage (x : BitVec 64) :
    Sail.BitVec.updateSubrange x 11 0 0#12 = BitVec.ofNat 64 (x.toNat / 4096 * 4096) := by
  have h : Sail.BitVec.updateSubrange x 11 0 0#12 = (x >>> 12) <<< 12 := by
    unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    have bits : ∀ i : Fin 64, (18446744073709547520#64)[i.val] = decide (12 ≤ i.val) := by decide
    ext i hi
    have k : (18446744073709547520#64)[i] = decide (12 ≤ i) := bits ⟨i, hi⟩
    by_cases c : i < 12
    · simp [c]
      intro h
      rw [k] at h
      have := of_decide_eq_true h
      omega
    · have e : 12 + (i - 12) = i := by omega
      have m : ¬ (i - 0 < 12) := by omega
      simp [c, e, m]
      rw [k, BitVec.getLsbD_eq_getElem hi]
      simp
      omega
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

variable [L : Load]

/-- The page of a code address moves with the load address. -/
theorem page {k : Nat} (h : k < 2^23) :
    Sail.BitVec.updateSubrange (Load.textAt + BitVec.ofNat 64 k) 11 0 0#12 =
      BitVec.ofNat 64 L.bias + BitVec.ofNat 64 ((Facts.ct.envelope + k) / 4096 * 4096) := by
  rw [clearPage, Load.toNat_at h, ← BitVec.ofNat_add]
  have := L.page
  unfold Load.origin
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The address that ADRP and ADD compute, moved with the load address. -/
theorem relative {pc u e o : BitVec 64} {k : Nat} (h : k < 2^23)
    (at_ : pc = Load.textAt + u + e + o) (sum : u + e + o = BitVec.ofNat 64 k) :
    Sail.BitVec.updateSubrange pc 11 0 0#12 =
      BitVec.ofNat 64 L.bias + BitVec.ofNat 64 ((Facts.ct.envelope + k) / 4096 * 4096) := by
  rw [at_, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc u, sum]
  exact page h

theorem shift {x y : BitVec 64} (h : x = y) :
    Load.layout.textBase + x = Load.layout.textBase + y := congrArg _ h

theorem shiftSub {x y u : BitVec 64} (h : x - y = u) :
    Load.layout.textBase + x - y = Load.layout.textBase + u := by
  subst h
  generalize Load.layout.textBase = p
  bv_omega

theorem pointTable :
    EC.tableAddress (Load.layout.textBase +
        (BitVec.ofNat 64 Symbols.ctEcmultGenOff - CtEcmultGen.entry)) =
      Load.layout.rodataBase + BitVec.ofNat 64 (Load.layout.gTableOff + 72) := by
  have pc := relative (k := Symbols.ctTableSelectOff + 12) (by decide +kernel)
    (show CtTableSelectBlocks.pcAt (Load.layout.textBase +
      (BitVec.ofNat 64 Symbols.ctEcmultGenOff - CtEcmultGen.entry)) 3 = _ from rfl)
    (by decide +kernel)
  unfold EC.tableAddress CtTableSelectBlocks.b0_g_5
  rw [getElem_setIfInBounds_eq _ (by decide), EC.addImm_gpr_val _ _ _ _ _ _ (by decide)]
  unfold CtTableSelectBlocks.b0_g_4
  rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]
  unfold IsaWitness.Release.Export.KitL1.addrRelU
  simp only [snapRegs, ite_true]
  rw [pc]
  show _ = BitVec.ofNat 64 (L.bias + Facts.ct.gTable) + BitVec.ofNat 64 72
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  exact congrArg (BitVec.ofNat 64 L.bias + ·) (by decide +kernel)

open CtSha256CompressBlocks SHA SHA.Compression in
theorem shaTable :
    Compression.tableAddress (Load.layout.textBase + ECDSA.Linked.shaUnit) =
      Load.layout.rodataBase + BitVec.ofNat 64 Load.layout.sha256KOff := by
  have pc := relative (k := Symbols.ctSha256CompressOff + 144) (by decide +kernel)
    (show CtSha256CompressBlocks.pcAt (Load.layout.textBase + ECDSA.Linked.shaUnit) 36 = _ from rfl)
    (by decide +kernel)
  unfold Compression.tableAddress
  simp [Setup.out, block4_out, b4_g_48, b4_g_47, b4_g_46, b4_g_45, b4_g_44, b4_g_43,
    b4_g_42, b4_g_41, b4_g_40, b4_g_39, b4_g_38]
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64, IsaWitness.Release.Export.KitL1.op64U, snapRegs,
    b4_g_37, AddressRelative.Adrp.operands, IsaWitness.Release.Export.KitL1.addrRelU]
  rw [pc]
  show _ = BitVec.ofNat 64 (L.bias + Facts.ct.gTable) + BitVec.ofNat 64 witnessLayout.sha256KOff
  rw [BitVec.ofNat_add]
  simp only [BitVec.add_assoc]
  exact congrArg (BitVec.ofNat 64 L.bias + ·) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadTable
end
