/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptJoined
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Mask r and s after computing the validity bit. The output flag lies outside the 496-byte stack frame. -/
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

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

open V (put putPair offPair outside afterLow band)

theorem outsideWrite {p : BitVec 64} {f : Nat → BitVec 8} {off len i n : Nat}
    {w : Walk.Bytes} (sep : ∀ j, j < 66 → beyond v.sp (p + BitVec.ofNat 64 j))
    (spEq : t.sp = v.sp - 496#64) (fit : i+n ≤ 496) (bound : off+len ≤ 66) :
    V.Same w (Walk.patch w (p + BitVec.ofNat 64 off) len f)
      (t.sp + BitVec.ofNat 64 i) n := by
  intro j hj
  unfold Walk.patch
  apply ite_eq_right
  intro hit
  let q := t.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j
  let b := p + BitVec.ofNat 64 off
  have less : (q-b).toNat < len := hit
  have away := sep (off+(q-b).toNat) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.ofNat_toNat,BitVec.setWidth_eq] at away
  change beyond v.sp (b+(q-b)) at away
  rw [show b+(q-b) = q by bv_omega] at away
  have far := outside away i n fit
  rw [← spEq,show q - (t.sp + BitVec.ofNat 64 i) = BitVec.ofNat 64 j by unfold q; bv_omega,
    BitVec.toNat_ofNat] at far
  omega

theorem firstWord {p : BitVec 64} (h : Reads s t.V p a.y) :
    ReadOK s t.V p 4 (a.y.d0.setWidth 32) := by
  refine ⟨?_,fun j hj => h.lo.normal j (by omega),by have := h.lo.low; omega⟩
  intro j hj
  rw [h.lo.bytes j (by omega)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [IsaWitness.Release.Export.SvebM1b.pair16, BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth,ite_eq_left (show 8 * j + i < 64 by omega)]
  simp [show 8 * j + i < 32 by omega]

theorem addrLdp264 (p : BitVec 64) :
    p + 400#64 + LoadStore.LdpOffset.offset ⟨1#1,111#7,10#5,29#5,9#5⟩ = p + 264#64 := by
  change p + 400#64 + (-136#64) = _
  bv_omega

theorem addrStp264 (p : BitVec 64) :
    p + 400#64 + LoadStore.StpOffset.offset ⟨1#1,111#7,10#5,29#5,9#5⟩ = p + 264#64 := by
  change p + 400#64 + (-136#64) = _
  bv_omega

theorem addrLdp280 (p : BitVec 64) :
    p + 400#64 + LoadStore.LdpOffset.offset ⟨1#1,113#7,13#5,29#5,12#5⟩ = p + 280#64 := by
  change p + 400#64 + (-120#64) = _
  bv_omega

theorem addrStp280 (p : BitVec 64) :
    p + 400#64 + LoadStore.StpOffset.offset ⟨1#1,113#7,10#5,29#5,12#5⟩ = p + 280#64 := by
  change p + 400#64 + (-120#64) = _
  bv_omega

theorem addrLdp232 (p : BitVec 64) :
    p + 400#64 + LoadStore.LdpOffset.offset ⟨1#1,107#7,13#5,29#5,9#5⟩ = p + 232#64 := by
  change p + 400#64 + (-168#64) = _
  bv_omega

theorem addrStp232 (p : BitVec 64) :
    p + 400#64 + LoadStore.StpOffset.offset ⟨1#1,107#7,12#5,29#5,9#5⟩ = p + 232#64 := by
  change p + 400#64 + (-168#64) = _
  bv_omega

theorem addrLdp248 (p : BitVec 64) :
    p + 400#64 + LoadStore.LdpOffset.offset ⟨1#1,109#7,13#5,29#5,10#5⟩ = p + 248#64 := by
  change p + 400#64 + (-152#64) = _
  bv_omega

theorem addrStp248 (p : BitVec 64) :
    p + 400#64 + LoadStore.StpOffset.offset ⟨1#1,109#7,10#5,29#5,9#5⟩ = p + 248#64 := by
  change p + 400#64 + (-152#64) = _
  bv_omega

variable (base : BitVec 64) (t : StateSnap) (y : BitVec 32) (r x : Limbs4)

def masked := block18_out base t.g t.sp t.fl t.V y r.d0 r.d1 r.d2 r.d3 x.d0 x.d1 x.d2 x.d3

attribute [local simp] b18_g_77 b18_g_78 b18_g_79 b18_g_80 b18_g_81 b18_g_82 b18_g_83 b18_g_84 b18_g_85 b18_g_86 b18_g_87 b18_g_88 b18_g_89 b18_g_90 b18_g_91 b18_g_94 b18_g_95 b18_g_96 b18_g_98 b18_g_99 b18_g_100 b18_g_101 b18_g_103 b18_g_104
  LogicalShift.And.operands LogicalShift.Eor.operands

theorem maskRun {v : StateSnap} (im : Code E base) (h : Frame s v t) (stack : ByteBudget E s t.sp 496)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (wr : WriteOK E s v.g[0] 1) (rd : ReadOK s t.V (t.sp + 64#64) 4 y)
    (rr : Reads s t.V (t.sp + 264#64) r) (rx : Reads s t.V (t.sp + 232#64) x) :
    Contract E (pcAt base 76) (pcAt base 105) (atSnap s t) (atSnap s (masked base t y r x)) := by
  have low := scalarOutput stack 29 (by decide)
  have high := scalarOutput stack 33 (by decide)
  have kept : ∀ (f : Nat → BitVec 8), Reads s (Walk.patch t.V v.g[0] 1 f) (t.sp + 232#64) x := by
    intro f
    apply rx.move
    simpa using outsideWrite (f := f) (w := t.V) (off := 0) (len := 1) (i := 232) (n := 32)
      sep h.sp (by decide) (by decide)
  have priorPair {w : Walk.Bytes} {p : BitVec 64} {lo hi : BitVec 64} {d : BitVec 128}
      (read : ReadOK s w p 16 d) (k : Nat) (fit : 16 ≤ k ∧ k ≤ 64) :
      ReadOK s (putPair w (p + BitVec.ofNat 64 k) lo hi) p 16 d := by
    refine transfer read ?_
    intro j hj
    apply offPair
    rw [show p + BitVec.ofNat 64 j - (p + BitVec.ofNat 64 k) =
        BitVec.ofNat 64 j - BitVec.ofNat 64 k by bv_omega,
      BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  apply block18 E im.good im.det s base t.g t.sp t.fl t.V y r.d0 r.d1 r.d2 r.d3 x.d0 x.d1 x.d2 x.d3 im.code
  constructor <;> try simp (disch := decide) [baseOf,read64,h.fp,h.out,show LoadStore.StrbImmU.offset ⟨0#12,19#5,8#5⟩ = 0#64 by decide +kernel,addrLdp264,addrLdp280,addrLdp232,
    addrLdp248,addrStp264,addrStp280,addrStp232,addrStp248,b18_V_92,b18_V_93,b18_V_97]
  · exact rd
  · have al := stack.align8_at 8
    change Mem.Store.isAligned (t.sp + 64#64) 8 = true at al
    change Mem.Store.isAligned (t.sp + 64#64) 4 = true
    simp only [Mem.Store.isAligned,beq_iff_eq] at al ⊢
    omega
  · intro _; simpa using stack.alignBits 0 (by decide)
  · exact rr.lo
  · rw [← show t.sp + 264#64 + 16#64 = t.sp + 280#64 by bv_omega]; exact rr.hi
  · exact wr
  · exact high.lo
  · exact high.al
  · rw [show t.sp + 264#64 = t.sp + 232#64 + BitVec.ofNat 64 32 by bv_omega]
    exact priorPair (kept _).lo 32 (by decide)
  · exact stack.write 280 16 (by decide)
  · exact stack.align8_at 35
  · rw [show t.sp + 264#64 = t.sp + 232#64 + 16#64 + BitVec.ofNat 64 16 by bv_omega,
      show t.sp + 280#64 = t.sp + 232#64 + 16#64 + BitVec.ofNat 64 32 by bv_omega,
      ← show t.sp + 232#64 + 16#64 = t.sp + 248#64 by bv_omega]
    exact priorPair (priorPair (kept _).hi 16 (by decide)) 32 (by decide)
  · exact low.lo
  · exact low.al
  · exact stack.write 248 16 (by decide)
  · exact stack.align8_at 31

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
