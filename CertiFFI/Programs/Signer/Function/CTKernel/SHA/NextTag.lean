/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextRetryCopy

/-! Build the 33-byte retry input and set up the in-place K update. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def Call.message (c : Call) := c.state.v.val.push 0 ++ ByteArray.empty

theorem Call.size (c : Call) : c.message.size = 33 := by
  simp [Call.message,c.state.v.property]

structure Update (c : Call) (t : StateSnap) : Prop extends Pair c c.state.k c.state.v t where
  result : t.g[0] = c.src + 32#64
  key : t.g[1] = c.src + 32#64
  msg : t.g[2] = c.sp + 15#64
  count : (low t.g[3]).toNat = c.message.size
  data : Seed.Segment t.V (c.sp + 15#64) c.message

section
variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] block3_out b3_g_17 b3_g_18 b3_g_19 b3_g_20

theorem tagArgs :
    let t := block3_out base g sp fl V
    t.g[0] = g[19] + 32#64 ∧ t.g[1] = g[19] + 32#64 ∧ t.g[2] = sp + 15#64 ∧
      (low t.g[3]).toNat = 33 := by
  have get (p : BitVec 64) (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs p r sp 0#4) = r[19] := rfl
  have movz (x : BitVec 32) :
      MoveWide.moveResult .MoveWideOp_Z 0#2 33#16 x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 33#16 0#32 := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
  <;> repeat' first | apply And.intro | rfl | decide +kernel

theorem tagSaved (i : Fin 31) (lo : 19 ≤ i.val) :
    (block3_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem tagStore : (block3_out base g sp fl V).V = Copy.put V (sp + 47#64) 0#8 := by
  have eq : b3_V_21 base g sp fl V =
      Walk.patch V (baseOf (b3_g_20 base g sp fl V) sp 31#5 +
        LoadStore.StrbImmU.offset ⟨47#12,31#5,31#5⟩) 1 (fun _ => 0#8) :=
    zeroStore _ _ (b3_g_20 base g sp fl V)
  simp [eq,baseOf,Copy.put]
  <;> rfl

theorem tagAccess {E : Env} {s₀ : State} (st : stackOK sp 31#5)
    (w : WriteOK E s₀ (sp + 47#64) 1) : Block3Ok E s₀ base g sp fl V := by
  constructor
  · exact w
  · exact st

end

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem tag (base : BitVec 64) (start : Start E c) (h : Moved c t) :
    Update c (block3_out base t.g t.sp t.fl t.V) := by
  have mem := tagStore base t.g t.sp t.fl t.V
  have off : t.sp + 47#64 = c.sp + 15#64 + 32#64 := by rw [h.sp,BitVec.add_assoc]; rfl
  rw [off] at mem
  obtain ⟨a,b,d,n⟩ := tagArgs base t.g t.sp t.fl t.V
  refine ⟨h.toPair.localStep start rfl (fun i lo _ => tagSaved base t.g t.sp t.fl t.V i lo) ?_,
    a.trans (by rw [h.src]),b.trans (by rw [h.src]),d.trans (by rw [h.sp]),n.trans c.size.symm,?_⟩
  · intro q far
    rw [mem]
    apply Copy.put_other
    intro eq
    rw [eq] at far
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
    omega
  · rw [mem]
    refine Seed.retry c.state ?_ (Copy.put_same ..)
    intro i
    rw [Copy.put_other _ _ (by bv_omega)]
    exact h.copied i

theorem tagged (im : Image E base) (start : Start E c)
    (w : WriteOK E c.s₀ (c.sp + 47#64) 1) :
    Contract E (pcAt base 16) (pcAt base 21) (holds c.s₀ (Moved c)) (holds c.s₀ (Update c)) := by
  apply fromHolds
  intro v h
  exact establish (block3 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code
    (tagAccess _ _ _ _ _ (by rw [h.sp]; exact start.slots.stack) (by rw [h.sp]; exact w)))
    (tag base start h)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
