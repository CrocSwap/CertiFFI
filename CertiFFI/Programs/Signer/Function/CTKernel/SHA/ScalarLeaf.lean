/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Join either scalar helper at its generated entry and pre-return PCs. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


namespace ScalarView

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem invoke {entry finish : BitVec 64} {word : BitVec 32} {imm : BitVec 26} {P : StateSnap → Prop}
    (im : Image E base) (i : Nat) (hi : i+1 < Gen.CtRfc6979Init.count)
    (site : Link E (pcAt base i) entry imm)
    (target : E.code entry word) (low : entry.toNat < 2 ^ 55)
    (ret : E.code finish (Branch.RET.encode ⟨30#5⟩)) (u : StateSnap)
    (body : Contract E entry finish (atSnap c.s₀ (linked (pcAt base i) t)) (atSnap c.s₀ u))
    (lr : u.g[30] = (linked (pcAt base i) t).g[30]) (post : P u)
    (forget : ∀ z, P z → P {z with fl := none}) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap c.s₀ t) (holds c.s₀ P) := by
  obtain ⟨w,resume⟩ := im.code.2 _ hi
  have addr := im.low _ hi
  have next : pcAt base (i+1) = pcAt base i + 4#64 := by
    unfold pcAt
    rw [Nat.mul_succ,BitVec.ofNat_add,← BitVec.add_assoc]
  rw [next] at resume addr ⊢
  apply Walk.OpStep.call im.good im.det site target low
  let R := fun z : StateSnap => P z ∧ z.g[30] = pcAt base i + 4#64
  have after : R u := ⟨post,lr.trans (by simp [linked])⟩
  refine Contract.seq (establish body after) ?_
  refine Contract.conseq (fun _ p => p) (returnThroughLR (P := R) im.good im.det ret resume addr
    (fun _ p => p.2) (fun z p => ⟨forget z p.1,p.2⟩)) ?_
  rintro _ ⟨z,h,snap⟩
  exact ⟨z,h.1,snap⟩

theorem written {i : Nat} (u : StateSnap) (sp : u.sp = t.sp)
    (pres : ∀ r (hr : r < 31), 19 ≤ r → u.g[r]'hr = (linked (pcAt base i) t).g[r]'hr)
    (same : ∀ q, 32 ≤ (q - t.g[0]).toNat → u.V q = t.V q) :
    Written t u := by
  refine ⟨sp,?_,same⟩
  intro j lo hi
  rw [pres _ j.isLt lo]
  simp (disch := omega) [linked]

end ScalarView

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
