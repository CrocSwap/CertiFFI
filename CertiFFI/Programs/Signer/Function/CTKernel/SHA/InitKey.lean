/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitScalar
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitCopy
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextRetryCopy

/-! Copy the 32-byte key next to the reduced message. The source cursor x22
is consumed. x21 remains the source for the optional data. -/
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

structure Keyed (c : Call) (t : StateSnap) : Prop extends Stable c t where
  flag : low t.g[20] = low c.init.g[4]
  key : Buffer t.V (c.buf + 33#64) c.key
  msg : Buffer t.V (c.buf + 65#64) (Drbg.reduceMsg c.msg)
  data : t.g[21] = c.init.g[3]
  outside : ∀ q, c.beyond q → t.V q = c.init.V q

structure Seeded (c : Call) (t : StateSnap) : Prop extends Stable c t where
  flag : low t.g[20] = low c.init.g[4]
  key : Buffer t.V (c.buf + 33#64) c.key
  msg : Buffer t.V (c.buf + 65#64) (Drbg.reduceMsg c.msg)
  data : ∀ d, c.data = some d → Buffer t.V (c.buf + 97#64) d

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Stable.localStep (h : Stable c t) (sp : u.sp = t.sp) (dst : u.g[19] = t.g[19])
    (regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 29 → u.g[i.val] = t.g[i.val])
    (mem : ∀ q, 176 ≤ (q - c.sp).toNat → u.V q = t.V q) :
    Stable c u := by
  refine ⟨sp.trans h.sp,dst.trans h.dst,
    fun i lo hi => (regs i lo hi).trans (h.regs i lo hi),?_,?_⟩
  · apply h.saved.transfer
    intro i lo hi
    apply mem
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro q out far
    refine (mem q ?_).trans (h.frame q out far)
    unfold Call.beyond at out
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega

abbrev keyRegs : Copy.Registers := ⟨22,8,9,10⟩

theorem keyed (h : Reduced c t) (target : t.g[8] = c.buf + 33#64)
    (p : Copy.Loop keyRegs t c.key 32 u) : Keyed c u := by
  have same (q : BitVec 64) (far : 32 ≤ (q - (c.buf + 33#64)).toNat) : u.V q = t.V q := by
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
    ?_,?_,(p.saved 21 (by decide) (by decide) (by decide) (by decide)).trans h.data,?_⟩
  · intro i lo hi
    apply p.saved <;> simp <;> omega
  · intro q far
    apply same
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega
  · rw [← target]
    exact p.finish
  · intro i
    refine (same _ ?_).trans (h.bytes i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro q out
    refine (same _ ?_).trans (h.outside q out)
    unfold Call.beyond at out
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega

theorem movz (x : BitVec 32) :
    MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 0#32 := rfl

attribute [local simp] block2_out b2_g_18 b2_g_19

theorem copyKey (im : Image E base) (h : Start E c)
    (a : Copy.Access E c.s₀ c.init.g[1] (c.buf + 33#64) 32) :
    Contract E (pcAt base 17) (pcAt base 23) (holds c.s₀ (Reduced c)) (holds c.s₀ (Keyed c)) := by
  apply fromHolds
  intro v pre
  let w := block2_out base v.g v.sp v.fl v.V
  have r (i : Fin 31) (lo : 19 ≤ i.val) : w.g[i.val] = v.g[i.val] := by
    simp (disch := omega) [w]
  have s : Reduced c w := ⟨pre.toEarly.transfer rfl (fun i lo _ _ => r i lo) (fun _ _ => rfl),
    (r 23 (by decide)).trans pre.cursor,pre.bytes⟩
  have target : w.g[8] = c.buf + 33#64 := by
    rw [← pre.cursor]
    simp (disch := decide) [w,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
    <;> rfl
  have count : (w.g[9].setWidth 32).toNat = 32 := by
    simp (disch := decide) [w,IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
    <;> decide +kernel
  have data : Buffer w.V w.g[22] c.key := by
    rw [s.key]
    intro i
    exact (s.outside _ (h.keySep i.val i.isLt)).trans (h.key i)
  rw [← s.key,← target] at a
  have edges := Copy.CtRfc6979Init.edges3 E c.s₀ base im.good im.det im.code
    (im.low 19 (by decide)) w c.key (by decide) a
  refine Contract.seq (block2 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code {}) ?_
  refine Contract.conseq (fun _ p => p) (edges.run data count) ?_
  rintro _ ⟨z,post,snap⟩
  exact ⟨z,keyed s target post,snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
