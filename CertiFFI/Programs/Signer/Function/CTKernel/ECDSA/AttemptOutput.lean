/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPoints
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyEffect

/-! Encode r at output+1 and low s at output+33. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

open V (Reads)
open Scalar.CtScToBytes (patchBytes32)
set_option maxRecDepth 40000

structure OutputSites (E : Env) (base sc : BitVec 64) : Prop where
  code : Gen.CtScToBytesBlocks.CodeAt E sc
  link : ∀ i : Nat, i = 105 ∨ i = 108 →
    ∃ w imm, BlSite E (pcAt base i) (Gen.CtScToBytesBlocks.pcAt sc 0) w imm

variable {E : Env} {s : State} {v t : StateSnap} {base sc : BitVec 64} {x : Limbs4}

theorem outputCall (im : Code E base) (ar : OutputSites E base sc)
    (dstByte : ∀ j, j < 66 → WriteOK E s (v.g[0] + BitVec.ofNat 64 j) 1)
    (i k : Nat) (site : (i = 105 ∧ k = 1) ∨ (i = 108 ∧ k = 33))
    (dst : t.g[0] = v.g[0] + BitVec.ofNat 64 k) (rd : Reads s t.V t.g[1] x) :
    ∃ u, Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (atSnap s u) ∧
      Restored t u ∧ u.V = patchBytes32 t.V (v.g[0] + BitVec.ofNat 64 k) (scToBytes x) := by
  obtain ⟨_,_,link⟩ := ar.link i (by omega)
  let g := t.g.setIfInBounds 30 (pcAt base i + 4#64)
  obtain ⟨r,f,saved,body⟩ := Scalar.CtScToBytes.ct_sc_to_bytes_contract E im.good im.det s sc
    ar.code g t.sp none t.V (v.g[0] + BitVec.ofNat 64 k) t.g[1] x
    (by simp [g,dst]) (by simp [g]) rd.lo rd.hi (by
      intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact dstByte _ (by omega))
  have lr : r[30] = pcAt base (i+1) := by rw [saved 30 (by decide) (by decide),nextPC]; simp [g]
  have fit : i+1 < Gen.CtEcdsaAttempt.count := by unfold Gen.CtEcdsaAttempt.count; omega
  have ret : RetSite E (Gen.CtScToBytesBlocks.pcAt sc 91) (pcAt base (i+1)) :=
    ⟨ar.code 91 (by decide),im.code.2 _ fit,im.low _ fit⟩
  have full := Scalar.retSnap im.good im.det body ret lr
  have run := Scalar.callSnap (fl := t.fl) (g := t.g) im.good im.det link (nextPC base i).symm full
  refine ⟨⟨r,t.sp,none,_⟩,run,⟨rfl,?_⟩,rfl⟩
  intro j lo hi
  simpa (disch := omega) [g] using saved j.val j.isLt lo

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
