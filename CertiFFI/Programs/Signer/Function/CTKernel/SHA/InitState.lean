/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitData

/-! Construct the initial V, K and retry word while preserving the seed bytes. -/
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


def initial : Rfc6979State := ⟨Sha.buffer 32 (fun _ => 0),Sha.buffer 32 (fun _ => 1),false⟩

structure Material (c : Call) (t : StateSnap) : Prop extends Stable c t where
  key : Buffer t.V (c.buf + 33#64) c.key
  msg : Buffer t.V (c.buf + 65#64) (Drbg.reduceMsg c.msg)
  data : ∀ d, c.data = some d → Buffer t.V (c.buf + 97#64) d

structure Pair (c : Call) (k v : Bytes 32) (t : StateSnap) : Prop extends Material c t where
  val : Buffer t.V c.dst v
  mac : Buffer t.V (c.dst + 32#64) k
  retry : Retry.WordAt t.V c.dst false

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Start.apart (h : Start E c) (q : BitVec 64) (near : (q - c.sp).toNat < 240) :
    68 ≤ (q - c.dst).toNat := by
  apply Classical.byContradiction
  intro bad
  have far := h.dstSep _ (Nat.lt_of_not_ge bad)
  rw [BitVec.ofNat_toNat,show c.dst + (q - c.dst).setWidth 64 = q by bv_omega] at far
  unfold Call.beyond at far
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at far near
  omega

theorem material (start : Start E c) (h : Seeded c t) (sp : u.sp = t.sp)
    (reg : ∀ i : Fin 31, 19 ≤ i.val → u.g[i.val] = t.g[i.val])
    (same : ∀ q, 68 ≤ (q - c.dst).toNat → u.V q = t.V q) : Material c u := by
  refine ⟨⟨sp.trans h.sp,(reg 19 (by decide)).trans h.dst,
    fun i lo hi => (reg i (by omega)).trans (h.regs i lo hi),?_,
    fun q out far => (same q far).trans (h.frame q out far)⟩,?_,?_,?_⟩
  · apply h.saved.transfer
    intro i lo hi
    apply same
    apply start.apart
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    refine (same _ (start.apart _ ?_)).trans (h.key i)
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    refine (same _ (start.apart _ ?_)).trans (h.msg i)
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro d hd i
    refine (same _ (start.apart _ ?_)).trans (h.data d hd i)
    unfold Call.buf
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

structure Ready (c : Call) (t : StateSnap) : Prop extends Pair c initial.k initial.v t where
  flag : low t.g[20] = low c.init.g[4]
  src : t.g[10] = c.dst
  dest : t.g[8] = c.buf
  count : (t.g[9].setWidth 32).toNat = 32

attribute [local simp] block9_out b9_g_40 b9_g_41 b9_g_42 LogicalShift.Orr.operands

theorem store (base : BitVec 64) (t : StateSnap) :
    b9_V_43 base t.g t.sp t.fl t.V = Retry.setFlag t.V t.g[19] false := by
  change Retry.setFlag t.V (b9_g_42 base t.g t.sp t.fl t.V)[19] false = _
  simp (disch := decide)

theorem ready (base : BitVec 64) (start : Start E c) (h : Seeded c t) (p : Fill.Progress t 32 u) :
    Ready c (block9_out base u.g u.sp u.fl u.V) := by
  have dst := (p.reg 19 (by decide)).trans h.dst
  have eq : u.g[19] = c.dst := dst
  have hv : Buffer u.V c.dst initial.v := by
    rw [← h.dst]
    intro i
    rw [p.v _ i.isLt]
    simp [initial,byte,Sha.buffer_get]
    <;> rfl
  have hk : Buffer u.V (c.dst + 32#64) initial.k := by
    rw [← h.dst]
    intro i
    rw [p.k _ i.isLt]
    simp [initial,byte,Sha.buffer_get]
    <;> rfl
  have pair := Retry.split_state.mp (Retry.publish (s := initial) hv hk)
  have mem := store base u
  rw [eq] at mem
  have reg (i : Fin 31) (lo : 19 ≤ i.val) :
      (block9_out base u.g u.sp u.fl u.V).g[i.val] = t.g[i.val] := by
    simp (disch := omega) [p.reg i lo]
  refine ⟨⟨material start h p.sp reg ?_,?_,?_,?_⟩,
    (congrArg low (reg 20 (by decide))).trans h.flag,?_,?_,?_⟩
  · intro q far
    simp only [block9_out,mem]
    have sep : 4 ≤ (q - (c.dst + 64#64)).toNat := by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
      omega
    refine Eq.trans (ite_eq_right (Nat.not_lt.mpr sep)) (p.frame _ ?_)
    rw [h.dst]
    omega
  · simp only [block9_out,mem]; exact pair.1
  · simp only [block9_out,mem]; exact pair.2.1
  · simp only [block9_out,mem]; exact pair.2.2
  · simp (disch := decide) [Next.moveX,read64,eq]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,p.sp,h.sp,Call.buf]
    <;> rfl
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
    <;> decide +kernel

structure Writes (E : Env) (c : Call) : Prop where
  bytes : ∀ i, i < 64 → WriteOK E c.s₀ (c.dst + BitVec.ofNat 64 i) 1
  flag : WriteOK E c.s₀ (c.dst + 64#64) 4
  align : Mem.Store.isAligned (c.dst + 64#64) 4 = true

theorem fillState (im : Image E base) (start : Start E c) (wr : Writes E c) :
    Contract E (pcAt base 31) (pcAt base 43) (holds c.s₀ (Seeded c)) (holds c.s₀ (Ready c)) := by
  apply fromHolds
  intro v h
  refine Contract.seq (Fill.contract im (init := v) (by rw [h.dst]; exact wr.bytes)) ?_
  apply fromHolds
  intro z p
  refine establish (block9 E im.good im.det c.s₀ base z.g z.sp z.fl z.V im.code ?_)
    (ready base start h p)
  have eq : z.g[19] = c.dst := (p.reg 19 (by decide)).trans h.dst
  constructor <;> simp (disch := decide) [baseOf,read64,eq]
  · exact wr.flag
  · exact wr.align

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
