/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitKey

/-! Optional 32-byte input: the skip edge needs no memory access to the data pointer. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

abbrev dataRegs : Copy.Registers := ⟨21,8,9,10⟩

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem seeded {d : Bytes 32} (hd : c.data = some d) (h : Keyed c t)
    (target : t.g[8] = c.buf + 97#64) (p : Copy.Loop dataRegs t d 32 u) : Seeded c u := by
  have same (q : BitVec 64) (far : 32 ≤ (q - (c.buf + 97#64)).toNat) : u.V q = t.V q := by
    apply p.memory
    intro i
    change q ≠ t.g[8] + BitVec.ofNat 64 i.val
    rw [target]
    intro e
    rw [e] at far
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
    omega
  refine ⟨h.toStable.localStep p.stack (p.saved 19 (by decide) (by decide) (by decide) (by decide))
    ?_ ?_,(congrArg low (p.saved 20 (by decide) (by decide) (by decide) (by decide))).trans h.flag,
    ?_,?_,?_⟩
  · intro i lo hi
    apply p.saved <;> simp <;> omega
  · intro q far
    apply same
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega
  · intro i
    refine (same _ ?_).trans (h.key i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    refine (same _ ?_).trans (h.msg i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro x hx
    rw [Option.some.inj (hx.symm.trans hd),← target]
    exact p.finish

attribute [local simp] block5_out b5_g_25 b5_g_26 b5_g_27

theorem copyData (im : Image E base) (h : Start E c) {d : Bytes 32} (hd : c.data = some d)
    (a : Copy.Access E c.s₀ c.init.g[3] (c.buf + 97#64) 32) :
    Contract E (pcAt base 24) (pcAt base 31) (holds c.s₀ (Keyed c)) (holds c.s₀ (Seeded c)) := by
  apply fromHolds
  intro v pre
  let w := block5_out base v.g v.sp v.fl v.V
  have r (i : Fin 31) (lo : 19 ≤ i.val) : w.g[i.val] = v.g[i.val] := by
    simp (disch := omega) [w]
  have s : Keyed c w := ⟨pre.toStable.localStep rfl (r 19 (by decide))
    (fun i lo _ => r i (by omega)) (fun _ _ => rfl),
    (congrArg low (r 20 (by decide))).trans pre.flag,pre.key,pre.msg,
    (r 21 (by decide)).trans pre.data,pre.outside⟩
  have target : w.g[8] = c.buf + 97#64 := by
    have get (r : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.op64U 8#5 (snapRegs (pcAt base 26) r v.sp 0#4) = r[8] := rfl
    unfold Call.buf
    rw [← pre.sp]
    simp (disch := decide) [w,IsaWitness.Release.Export.KitL1.addSubImmU_val64,get]
    <;> rfl
  have count : (w.g[9].setWidth 32).toNat = 32 := by
    simp (disch := decide) [w,IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
    <;> decide +kernel
  have data : Buffer w.V w.g[21] d := by
    rw [s.data]
    intro i
    exact (s.outside _ (h.dataSep (by rw [hd]; rfl) i.val i.isLt)).trans (h.data d hd i)
  rw [← s.data,← target] at a
  have edges := Copy.CtRfc6979Init.edges6 E c.s₀ base im.good im.det im.code
    (im.low 27 (by decide)) w d (by decide) a
  refine Contract.seq (block5 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) ?_
  refine Contract.conseq (fun _ p => p) (edges.run data count) ?_
  rintro _ ⟨z,post,snap⟩
  exact ⟨z,seeded hd s target post,snap⟩

theorem optional (im : Image E base) (start : Start E c)
    (a : c.data.isSome → Copy.Access E c.s₀ c.init.g[3] (c.buf + 97#64) 32) :
    Contract E (pcAt base 23) (pcAt base 31) (holds c.s₀ (Keyed c)) (holds c.s₀ (Seeded c)) := by
  apply fromHolds
  intro v h
  have flag : cbzIsZero 0#1 20#5 v.g = !c.data.isSome := by
    change (low v.g[20] == 0#32) = _
    rw [h.flag]
    by_cases e : low c.init.g[4] = 0#32
    · have no : c.data.isSome = false := Bool.eq_false_iff.mpr (fun yes => start.flag.mpr yes e)
      rw [e,no]; rfl
    · simp [e,start.flag.mp e]
  cases hd : c.data with
  | none =>
    refine establish (block4_taken E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}
      (im.target 31 (by decide) (by decide +kernel)) (flag.trans (by rw [hd]; rfl))) ?_
    exact ⟨⟨h.sp,h.dst,h.regs,h.saved,h.frame⟩,h.flag,h.key,h.msg,by simp [hd]⟩
  | some d =>
    refine Contract.seq (establish (block4_fall E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}
      (im.target 31 (by decide) (by decide +kernel)) (flag.trans (by rw [hd]; rfl))) ?_)
      (copyData im start hd (a (by rw [hd]; rfl)))
    exact ⟨⟨h.sp,h.dst,h.regs,h.saved,h.frame⟩,h.flag,h.key,h.msg,h.data,h.outside⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
