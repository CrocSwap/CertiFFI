/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitState

/-! The two copies of V and both tag stores can change only the 33-byte prefix. -/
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


variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Start.prefix (h : Start E c) {i : Nat} (hi : i < 68) :
    33 ≤ (c.dst + BitVec.ofNat 64 i - c.buf).toNat := by
  have sep := h.dstSep i hi
  unfold Call.beyond at sep
  unfold Call.buf
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at sep ⊢
  omega

theorem Pair.writePrefix {k v : Bytes 32} (h : Pair c k v t) (start : Start E c)
    (sp : u.sp = t.sp) (dst : u.g[19] = t.g[19])
    (regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 29 → u.g[i.val] = t.g[i.val])
    (mem : ∀ q, 33 ≤ (q - c.buf).toNat → u.V q = t.V q) : Pair c k v u := by
  refine ⟨⟨h.toStable.localStep sp dst regs ?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro q far
    apply mem
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega
  · intro i
    refine (mem _ ?_).trans (h.key i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    refine (mem _ ?_).trans (h.msg i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro d hd i
    refine (mem _ ?_).trans (h.data d hd i)
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · exact fun i => (mem _ (start.prefix (i := i.val) (by omega))).trans (h.val i)
  · intro i
    refine (mem _ ?_).trans (h.mac i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply start.prefix
    omega
  · intro i hi
    refine (mem _ ?_).trans (h.retry i hi)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply start.prefix
    omega

structure Prefix (c : Call) (k v : Bytes 32) (t : StateSnap) : Prop extends Pair c k v t where
  value : Buffer t.V c.buf v

theorem prefixCopy {k v : Bytes 32} (start : Start E c) (h : Pair c k v t)
    {r : Copy.Registers} (p : Copy.Loop r t v 32 u) (dest : t.g[r.dst.val] = c.buf)
    (dst : u.g[19] = t.g[19])
    (regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 29 → u.g[i.val] = t.g[i.val]) :
    Prefix c k v u := by
  refine ⟨h.writePrefix start p.stack dst regs ?_,?_⟩
  · intro q far
    apply p.memory
    intro i eq
    rw [dest] at eq
    rw [eq] at far
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
    omega
  · rw [← dest]; exact p.finish

structure First (c : Call) (t : StateSnap) : Prop extends Prefix c initial.k initial.v t where
  flag : low t.g[20] = low c.init.g[4]

theorem firstCopy (im : Image E base) (start : Start E c)
    (a : Copy.Access E c.s₀ c.dst c.buf 32) :
    Contract E (pcAt base 43) (pcAt base 47) (holds c.s₀ (Ready c)) (holds c.s₀ (First c)) := by
  apply fromHolds
  intro w h
  rw [← h.src,← h.dest] at a
  have edges := Copy.CtRfc6979Init.edges10 E c.s₀ base im.good im.det im.code
    (im.low 43 (by decide)) w initial.v (by decide) a
  have data : Buffer w.V w.g[10] initial.v := by rw [h.src]; exact h.val
  refine Contract.conseq (fun _ p => p) (edges.run data h.count) ?_
  rintro _ ⟨z,p,snap⟩
  refine ⟨z,⟨prefixCopy start h.toPair p h.dest (p.saved 19 (by decide) (by decide)
    (by decide) (by decide)) ?_,(congrArg low (p.saved 20 (by decide) (by decide)
    (by decide) (by decide))).trans h.flag⟩,snap⟩
  intro i lo hi
  apply p.saved <;> simp <;> omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
