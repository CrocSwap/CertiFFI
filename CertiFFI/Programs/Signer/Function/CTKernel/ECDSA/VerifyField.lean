/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMap

/-! Supply field code, return words and all 36 internal links. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open CertiFFI.Card Walk.OpStep Walk.Region
open IsaWitness.Forms.Impl.Forms
open Linked Gen

variable {E : Env} {root : BitVec 64}


private theorem extent {unit entry : BitVec 64} {n : Nat} {words : Nat → BitVec 32}
    (good : E.Safe) (a : mapped E root unit entry n words) (small : 0 < n ∧ n < 1024) :
    (root + unit + entry).toNat + 4 * n ≤ 2^55 := by
  have lo := good.low _ _ (a 0 small.1)
  have hi := good.low _ _ (a (n-1) (by omega))
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at lo hi ⊢
  omega

theorem fieldImage (good : E.Safe) (a : FieldSymbols E root) : FieldImage E (root + fieldUnit) := by
  refine ⟨a.feNorm,a.feCmov,fun i hi _ => a.feIsZero i hi,
    ⟨covered a.feAdd CtFeAddBlocks.blockIndices (by decide +kernel),a.feAdd _ (by decide)⟩,
    ⟨covered a.feSub CtFeSubBlocks.blockIndices (by decide +kernel),a.feSub _ (by decide)⟩,
    ⟨covered a.feMul CtFeMulBlocks.blockIndices (by decide +kernel),a.feMul _ (by decide)⟩,
    fun i hi _ => a.feSqr i hi,fun i hi _ => a.feSqrN i hi,
    extent good a.feSqrN (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨fun i hi _ => a.feInv i hi, extent good a.feInv (by decide),?_,?_,?_⟩
    · exact group good a.feInv a.feSqr [7,14] (by decide) (by decide +kernel)
    · exact group good a.feInv a.feSqrN [22,30,38,46,54,62,70,78,86,94,102,110,118]
        (by decide) (by decide +kernel)
    · exact group good a.feInv a.feMul [11,18,26,34,42,50,58,66,74,82,90,98,106,114,122]
        (by decide) (by decide +kernel)
  · exact group good a.feAdd a.feNorm [21] (by decide) (by decide +kernel) 21 (by decide)
  · exact group good a.feSub a.feNorm [37] (by decide) (by decide +kernel) 37 (by decide)
  · exact group good a.feMul a.feNorm [126] (by decide) (by decide +kernel) 126 (by decide)
  · exact group good a.feIsZero a.feNorm [8] (by decide) (by decide +kernel) 8 (by decide)
  · exact group good a.feSqr a.feMul [3] (by decide) (by decide +kernel) 3 (by decide)
  · exact group good a.feSqrN a.feSqr [13] (by decide) (by decide +kernel) 13 (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
