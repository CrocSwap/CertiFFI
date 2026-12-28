/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitMessage

/-! Arguments and zero separator for the first update. -/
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
set_option maxHeartbeats 350000


attribute [local simp] block11_out b11_g_57 b11_g_55 b11_g_54 b11_g_53 b11_g_52
  LogicalShift.Orr.operands

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem tagMem (base : BitVec 64) (h : First c t) : (block11_out base t.g t.sp t.fl t.V).V =
    Copy.put t.V (c.buf + 32#64) (0 : UInt8).toBitVec := by
    have eq : b11_V_56 base t.g t.sp t.fl t.V =
        Walk.patch t.V (t.sp + 79#64) 1 (fun _ => 0#8) :=
      zeroStore _ _ (b11_g_55 base t.g t.sp t.fl t.V)
    simp only [block11_out,eq]
    rw [h.sp,Call.buf,BitVec.add_assoc]
    rfl

theorem tagReg (base : BitVec 64) (t : StateSnap) (i : Fin 31) (lo : 19 ≤ i.val) (a : i.val ≠ 20) (b : i.val ≠ 21) :
      (block11_out base t.g t.sp t.fl t.V).g[i.val] = t.g[i.val] := by
    simp (disch := omega) [b11_g_51,b11_g_50,b11_g_49,b11_g_48,Conditional.Csel.operands]

theorem tagArgs (base : BitVec 64) (h : First c t) :
    let z := (block11_out base t.g t.sp t.fl t.V)
    z.g[0] = c.dst + 32#64 ∧ z.g[1] = c.dst + 32#64 ∧ z.g[2] = c.buf ∧ z.g[21] = c.buf := by
  have get (pc : BitVec 64) (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc r t.sp 0#4) = r[19] := rfl
  have dst : (b11_g_51 base t.g t.sp t.fl t.V)[19] = c.dst := by
    simp (disch := decide) [b11_g_51,b11_g_50,b11_g_49,b11_g_48,Conditional.Csel.operands,h.dst]
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,dst]
  <;> simp only [h.sp,Call.buf]
  <;> repeat' first | apply And.intro | rfl

theorem tagCount (base : BitVec 64) (start : Start E c) (h : First c t) :
    let z := (block11_out base t.g t.sp t.fl t.V)
    (low z.g[3]).toNat = c.length ∧ (low z.g[20]).toNat = c.length := by
  have sel : (low (b11_g_51 base t.g t.sp t.fl t.V)[20]).toNat = c.length := by
    rw [Length.selected,h.flag]
    unfold Call.length
    by_cases e : low c.init.g[4] = 0#32
    · have no : c.data.isSome = false := Bool.eq_false_iff.mpr (fun yes => start.flag.mpr yes e)
      rw [e,no]; rfl
    · simp [e,start.flag.mp e]
  simp (disch := decide) [mov,Walk.WordResult.read,sel]

theorem firstTag (base : BitVec 64) (start : Start E c) (h : First c t) :
    Update c initial 0 (block11_out base t.g t.sp t.fl t.V) := by
  let z := block11_out base t.g t.sp t.fl t.V
  have mem := tagMem base h
  have reg := tagReg base t
  have p := writeTag start h.toPair (u := z) (by simp only [z,block11_out]) (reg 19 (by decide) (by decide) (by decide))
    (fun i lo _ => reg i (by omega) (by omega) (by omega)) mem
  obtain ⟨a,b,d,e⟩ := tagArgs base h
  obtain ⟨n,m⟩ := tagCount base start h
  exact ⟨p,a,b,d,n,m,fun _ => e,makeInput initial 0 h.toPrefix mem p⟩

theorem tagZero (im : Image E base) (start : Start E c) (w : WriteOK E c.s₀ (c.sp + 79#64) 1) :
    Contract E (pcAt base 47) (pcAt base 57) (holds c.s₀ (First c))
      (holds c.s₀ (Update c initial 0)) := by
  apply fromHolds
  intro v h
  refine establish (block11 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code ?_)
    (firstTag base start h)
  rw [h.sp]
  exact ⟨w,start.slots.stack⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
