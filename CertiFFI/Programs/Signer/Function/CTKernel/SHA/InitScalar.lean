/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitCall

/-! Compose the generated entry and address setup with the scalar contracts. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem decodeArgs (base : BitVec 64) (h : Start E c) :
    DecodeArgs c (block0_out base c.init.g c.init.sp c.init.fl c.init.V) := by
  have mem (q : BitVec 64) (out : c.beyond q) :
      (block0_out base c.init.g c.init.sp c.init.fl c.init.V).V q = c.init.V q := by
    apply Front.frame
    unfold Call.beyond Call.sp at out
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega
  obtain ⟨sp,dst,flag,data,key,p,q⟩ := Front.arguments base c.init.g c.init.sp c.init.fl c.init.V
  refine ⟨⟨⟨sp,dst,Front.savedReg base c.init.g c.init.sp c.init.fl c.init.V,
    Front.saved base c.init.g c.init.sp c.init.fl c.init.V h.slots,fun q out _ => mem q out⟩,
    flag,data,key,mem⟩,p,q,?_⟩
  rw [q]
  intro i
  exact (mem _ (h.msgSep i.val i.isLt)).trans (h.msg i)

section
variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] b1_g_14 b1_g_15 b1_g_16 block1_out

theorem pointers :
    let t := block1_out base g sp fl V
    t.g[0] = sp + 47#64 + 65#64 ∧ t.g[1] = sp + 8#64 ∧ t.g[23] = sp + 47#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 23#5 (snapRegs (pcAt base 15) r sp 0#4) = r[23] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get]
  <;> exact ⟨rfl,rfl,rfl⟩

theorem passthrough (i : Fin 31) (lo : 19 ≤ i.val) (ne : i.val ≠ 23) :
    (block1_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

end

theorem encodeArgs (base : BitVec 64) (h : DecodeArgs c t) (post : Decoded c t u) :
    EncodeArgs c (block1_out base u.g u.sp u.fl u.V) := by
  have early : Early c u := h.toEarly.transfer post.sp (fun i lo _ hi => post.regs i lo hi) (by
    intro q far
    apply post.same
    rw [h.target]
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega)
  obtain ⟨a,b,d⟩ := pointers base u.g u.sp u.fl u.V
  refine ⟨early.transfer rfl (fun i lo ne _ => passthrough base u.g u.sp u.fl u.V i lo ne)
    (fun _ _ => rfl),a.trans (by rw [early.sp]; rfl),b.trans (by rw [early.sp]),?_,
    d.trans (by rw [early.sp]; rfl)⟩
  rw [b.trans (show u.sp + 8#64 = t.g[0] by rw [early.sp,h.target])]
  exact post.value

theorem reduced (h : EncodeArgs c t) (post : Encoded c t u) : Reduced c u := by
  refine ⟨h.toEarly.transfer post.sp (fun i lo _ hi => post.regs i lo hi) ?_,
    (post.regs 23 (by decide) (by decide)).trans h.cursor,?_⟩
  · intro q far
    apply post.same
    rw [h.target]
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega
  · obtain ⟨b,buf,dec⟩ := post.value
    rw [h.target,Reduction.scalar_calls c.msg b c.scalar rfl dec] at buf
    exact buf

theorem scalar (im : Image E base) (start : Start E c) (calls : ScalarCalls E base c) :
    Contract E (pcAt base 0) (pcAt base 17) (atSnap c.s₀ c.init)
      (holds c.s₀ (Reduced c)) := by
  have h := decodeArgs base start
  refine Contract.seq (block0 E im.good im.det c.s₀ base c.init.g c.init.sp c.init.fl
    c.init.V im.code (Front.access base _ _ _ _ start.slots)) ?_
  refine Contract.seq (calls.decode _ h) ?_
  apply fromHolds
  intro v dec
  refine Contract.seq (block1 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) ?_
  have pre := encodeArgs base h dec
  refine Contract.conseq (fun _ p => p) (calls.encode _ pre) ?_
  rintro _ ⟨w,post,snap⟩
  exact ⟨w,reduced pre post,snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
