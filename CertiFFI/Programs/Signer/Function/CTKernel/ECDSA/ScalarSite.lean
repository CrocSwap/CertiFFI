/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InitPost

public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Permissions
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarJoins


/-! Slice the caller budget again for the two scalar calls inside initialization. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open CertiFFI.Math.Limbs4

open SHA.Init.ScalarView Walk.CalleeFrame

structure ScalarSite (E : Env) (sha scalar : BitVec 64) : Prop where
  fromCode : Gen.CtScFromBytesBlocks.CodeAt E scalar
  fromLow : (Gen.CtScFromBytesBlocks.pcAt scalar 0).toNat < 2 ^ 55
  fromLink : ∃ imm, Link E (Gen.CtRfc6979InitBlocks.pcAt sha 12)
    (Gen.CtScFromBytesBlocks.pcAt scalar 0) imm
  toCode : Gen.CtScToBytesBlocks.CodeAt E scalar
  toLow : (Gen.CtScToBytesBlocks.pcAt scalar 0).toNat < 2 ^ 55
  toLink : ∃ imm, Link E (Gen.CtRfc6979InitBlocks.pcAt sha 16)
    (Gen.CtScToBytesBlocks.pcAt scalar 0) imm

variable {E : Env} {base scalar : BitVec 64} {c : Call} {tab : Table} {t : StateSnap}

theorem nestedSites {n : SHA.Init.Call} (p : Permissions E c) (l : Located c n)
    (state : n.s₀ = c.s₀) (s : ScalarSite E tab.shaBase scalar) :
    SHA.Init.ScalarView.Sites E tab.shaBase scalar n := by
  have budget : ByteBudget E n.s₀ n.sp 240 := by
    rw [state,l.stack]
    have sub := p.nested.slice 223 240 (by decide)
    rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16 * 223) = c.sp - 240#64 by bv_omega] at sub
    exact sub
  refine ⟨s.fromCode,s.fromLow,s.fromLink,?_,?_,s.toCode,s.toLow,s.toLink,?_,?_⟩
  · rw [l.msg,state]; exact ⟨p.msg.normal,p.msg.low⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    refine ⟨budget.write _ _ (by omega),?_⟩
    rcases hj with rfl|rfl
    · exact budget.align8_at 1
    · exact budget.align8_at 3
  · constructor
    · intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact budget.normal _ (by omega)
    · have := budget.low
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
  · intro j hj
    unfold SHA.Init.Call.buf
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (budget.write _ 1 (by omega)).1

theorem initialCalls (p : Permissions E c) (s : InitSite E base c tab)
    (sc : ScalarSite E tab.shaBase scalar) (h : Accepted c t) :
    SHA.Init.ScalarCalls E tab.shaBase (initCall base c tab t) :=
  scalarCalls s.image (nestedSites (tab := tab) p (locate base tab h) rfl sc)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
end
