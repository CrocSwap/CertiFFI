/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptRecovery
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptOutput

/-! Join both scalar serializations while preserving the second source and the saved registers. -/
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

variable {E : Env} {s : State} {v t u : StateSnap} {base sc : BitVec 64} {r x : Limbs4}

private theorem setup106 (im : Code E base) (fp : t.g[29] = t.sp + 400#64) :
    ∃ u, Contract E (pcAt base 106) (pcAt base 108) (atSnap s t) (atSnap s u) ∧
      Restored t u ∧ u.V = t.V ∧ u.g[0] = t.g[19] + 33#64 ∧ u.g[1] = t.sp + 232#64 := by
  have read (g : Vector (BitVec 64) 31) (pc : BitVec 64) :
      IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g t.sp 0#4) = g[29] := rfl
  have out (g : Vector (BitVec 64) 31) (pc : BitVec 64) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc g t.sp 0#4) = g[19] := rfl
  refine ⟨_,block19 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,
    ⟨rfl,?_⟩,rfl,?_⟩
  · intro j lo hi
    simp (disch := omega) [block19_out,b19_g_108,b19_g_107]
  · simp (disch := decide) [block19_out,b19_g_108,b19_g_107,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read,out,fp]
    <;> first | rfl | constructor
    all_goals first | rfl | (change t.sp + 400#64 - 168#64 = _; bv_omega)

def serialized (w : Walk.Bytes) (dst : BitVec 64) (r x : Limbs4) :=
  patchBytes32 (patchBytes32 w (dst + 1#64) (scToBytes r)) (dst + 33#64) (scToBytes x)

theorem serializeBoth (im : Code E base) (ar : OutputSites E base sc)
    (dstByte : ∀ j, j < 66 → WriteOK E s (v.g[0] + BitVec.ofNat 64 j) 1)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (spEq : t.sp = v.sp - 496#64) (fp : t.g[29] = t.sp + 400#64)
    (out : t.g[19] = v.g[0]) (dst : t.g[0] = v.g[0] + 1#64)
    (rr : Reads s t.V t.g[1] r) (rx : Reads s t.V (t.sp + 232#64) x) :
    ∃ u, Contract E (pcAt base 105) (pcAt base 109) (atSnap s t) (atSnap s u) ∧
      Restored t u ∧ u.V = serialized t.V v.g[0] r x := by
  obtain ⟨a,ra,ea,ma⟩ := outputCall im ar dstByte 105 1 (by decide) dst rr
  have fa : a.g[29] = a.sp + 400#64 := by
    rw [ea.sp]
    exact (ea.regs 29 (by decide) (by decide)).trans fp
  obtain ⟨b,rb,eb,mb,p,q⟩ := setup106 (s := s) im fa
  rw [show a.g[19] = v.g[0] from (ea.regs 19 (by decide) (by decide)).trans out] at p
  have rd : Reads s b.V b.g[1] x := by
    rw [q,ea.sp,mb,ma]
    exact rx.move (outsideWrite (off := 1) (len := 32) (i := 232) sep spEq (by decide) (by decide))
  obtain ⟨u,rc,ec,mc⟩ := outputCall im ar dstByte 108 33 (by decide) p rd
  refine ⟨u,(ra.seq rb).seq rc,⟨ec.sp.trans (eb.sp.trans ea.sp),?_⟩,?_⟩
  · intro j lo hi
    exact (ec.regs j lo hi).trans ((eb.regs j lo hi).trans (ea.regs j lo hi))
  · rw [mc,mb,ma]; rfl

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
