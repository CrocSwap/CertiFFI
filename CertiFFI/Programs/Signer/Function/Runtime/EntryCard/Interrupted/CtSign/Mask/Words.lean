/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Path
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Suspects
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Load
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPlacement

/-! All 2980 words of the signing kernel's text pass the check, and the 40 symbols leave no gap. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
open CertiFFI.Card.Walk.Listing (Text)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Card.CTKernel
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def textOk (t : Text) : Bool := (List.range t.count).all fun i => wordQuick (t.words i)

private theorem okCtFeCmov : textOk CtFeCmov.listing = true := by decide +kernel
private theorem okCtFeNorm : textOk CtFeNorm.listing = true := by decide +kernel
private theorem okCtFeIsZero : textOk CtFeIsZero.listing = true := by decide +kernel
private theorem okCtFeAdd : textOk CtFeAdd.listing = true := by decide +kernel
private theorem okCtFeSub : textOk CtFeSub.listing = true := by decide +kernel
private theorem okCtFeNeg : textOk CtFeNeg.listing = true := by decide +kernel
private theorem okCtFeMul : textOk CtFeMul.listing = true := by decide +kernel
private theorem okCtFeSqr : textOk CtFeSqr.listing = true := by decide +kernel
private theorem okCtFeSqrN : textOk CtFeSqrN.listing = true := by decide +kernel
private theorem okCtFeInv : textOk CtFeInv.listing = true := by decide +kernel
private theorem okCtFeFromBytes : textOk CtFeFromBytes.listing = true := by decide +kernel
private theorem okCtFeToBytes : textOk CtFeToBytes.listing = true := by decide +kernel
private theorem okCtScCmov : textOk CtScCmov.listing = true := by decide +kernel
private theorem okCtScIsZero : textOk CtScIsZero.listing = true := by decide +kernel
private theorem okCtScIsCanonical : textOk CtScIsCanonical.listing = true := by decide +kernel
private theorem okCtScIsHigh : textOk CtScIsHigh.listing = true := by decide +kernel
private theorem okCtScNeg : textOk CtScNeg.listing = true := by decide +kernel
private theorem okCtScAdd : textOk CtScAdd.listing = true := by decide +kernel
private theorem okCtScMul : textOk CtScMul.listing = true := by decide +kernel
private theorem okCtScSqrN : textOk CtScSqrN.listing = true := by decide +kernel
private theorem okCtScInv : textOk CtScInv.listing = true := by decide +kernel
private theorem okCtScFromBytes : textOk CtScFromBytes.listing = true := by decide +kernel
private theorem okCtScToBytes : textOk CtScToBytes.listing = true := by decide +kernel
private theorem okCtGeCmov : textOk CtGeCmov.listing = true := by decide +kernel
private theorem okCtGejCmov : textOk CtGejCmov.listing = true := by decide +kernel
private theorem okCtTableSelect : textOk CtTableSelect.listing = true := by decide +kernel
private theorem okCtGejDouble : textOk CtGejDouble.listing = true := by decide +kernel
private theorem okCtGejAddGe : textOk CtGejAddGe.listing = true := by decide +kernel
private theorem okCtGejAdd : textOk CtGejAdd.listing = true := by decide +kernel
private theorem okCtEcmultGen : textOk CtEcmultGen.listing = true := by decide +kernel
private theorem okCtEcmult : textOk CtEcmult.listing = true := by decide +kernel
private theorem okCtGejToAffine : textOk CtGejToAffine.listing = true := by decide +kernel
private theorem okCtSha256Compress : textOk CtSha256Compress.listing = true := by decide +kernel
private theorem okCtHmacSha256 : textOk CtHmacSha256.listing = true := by decide +kernel
private theorem okCtRfc6979Init : textOk CtRfc6979Init.listing = true := by decide +kernel
private theorem okCtRfc6979Next : textOk CtRfc6979Next.listing = true := by decide +kernel
private theorem okCtEcdsaAttempt : textOk CtEcdsaAttempt.listing = true := by decide +kernel
private theorem okCtEcdsaVerifyKey : textOk CtEcdsaVerifyKey.listing = true := by decide +kernel
private theorem okCtEcdsaSignInner : textOk CtEcdsaSignInner.listing = true := by decide +kernel
private theorem okCtEcdsaSignEnvelope : textOk CtEcdsaSignEnvelope.listing = true := by decide +kernel

theorem symbols_ok : ∀ p ∈ Shared.symbols, textOk p.text = true := by
  simp only [Shared.symbols, List.forall_mem_cons, Shared.bindSymbol]
  exact ⟨okCtFeCmov, okCtFeNorm, okCtFeIsZero, okCtFeAdd, okCtFeSub, okCtFeNeg, okCtFeMul, okCtFeSqr,
    okCtFeSqrN, okCtFeInv, okCtFeFromBytes, okCtFeToBytes, okCtScCmov, okCtScIsZero, okCtScIsCanonical,
    okCtScIsHigh, okCtScNeg, okCtScAdd, okCtScMul, okCtScSqrN, okCtScInv, okCtScFromBytes,
    okCtScToBytes, okCtGeCmov, okCtGejCmov, okCtTableSelect, okCtGejDouble, okCtGejAddGe, okCtGejAdd,
    okCtEcmultGen, okCtEcmult, okCtGejToAffine, okCtSha256Compress, okCtHmacSha256, okCtRfc6979Init,
    okCtRfc6979Next, okCtEcdsaAttempt, okCtEcdsaVerifyKey, okCtEcdsaSignInner, okCtEcdsaSignEnvelope,
    fun _ h => by cases h⟩

private theorem noGap : ((List.range 2980).all fun j => Shared.symbols.any fun p =>
    decide (p.off ≤ 4 * j) && decide (4 * j < p.off + 4 * p.text.count)) = true := by decide +kernel

private theorem size : witnessLayout.textLen = 4 * 2980 := by decide +kernel

/-- The text of the signing kernel, at every address that `Load` admits. -/
theorem covered [Load] : Covered Load.layout witnessImage := by
  intro i lt al
  have size : (Load.layout).textLen = 4 * 2980 := size
  rw [size] at lt ⊢
  have hit := List.all_eq_true.mp noGap (i / 4) (List.mem_range.mpr (by omega))
  obtain ⟨p, mem, h⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have sym := p.proof
  have off := sym.aligned
  have hj : (i - p.off) / 4 < p.text.count := by omega
  have eq : i = p.off + 4 * ((i - p.off) / 4) := by omega
  have word := sym.wordsAt _ hj
  rw [← eq] at word
  refine ⟨by omega, ?_, ?_⟩
  · exact word ▸ sym.static _ hj
  · have ok := List.all_eq_true.mp (symbols_ok p mem) _ (List.mem_range.mpr hj)
    exact word ▸ wordQuick_keeps ok

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
