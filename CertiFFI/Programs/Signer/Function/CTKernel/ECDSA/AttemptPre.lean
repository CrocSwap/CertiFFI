/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.RoundArgs

/-! At the attempt site the nonce occupies [72,104), the output [4,70)
and the next DRBG state [140,208). The output and nested stack may
change independently. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Generated (c : Call) (i : Nat) (t : StateSnap) : Prop extends Stable c t where
  keyOK : c.es.secretValid c.a.sk = true
  count : (t.g[22].setWidth 32).toNat = 256 - i
  state : SHA.Buffer t.V (c.sp + 140#64) (Drbg.pack (c.a.state (i+1)))
  data : SHA.Buffer t.V (c.sp + 72#64) (c.a.nonce i)

structure AttemptArgs (c : Call) (nonce : Bytes 32) (v : StateSnap) : Prop where
  sp : v.sp = c.sp
  dst : v.g[0] = c.sp + 4#64
  key : v.g[1] = c.init.g[1]
  msg : v.g[2] = c.init.g[2]
  src : v.g[3] = c.sp + 72#64
  skBytes : SHA.Buffer v.V v.g[1] c.a.sk
  msgBytes : SHA.Buffer v.V v.g[2] c.a.msg
  nonceBytes : SHA.Buffer v.V v.g[3] nonce
  keySep : ∀ j, j < 32 → beyond v.sp (v.g[1] + BitVec.ofNat 64 j) ∧
    66 ≤ (v.g[1] + BitVec.ofNat 64 j - v.g[0]).toNat
  msgSep : ∀ j, j < 32 → beyond v.sp (v.g[2] + BitVec.ofNat 64 j) ∧
    66 ≤ (v.g[2] + BitVec.ofNat 64 j - v.g[0]).toNat
  nonceSep : ∀ j, j < 32 → beyond v.sp (v.g[3] + BitVec.ofNat 64 j) ∧
    66 ≤ (v.g[3] + BitVec.ofNat 64 j - v.g[0]).toNat
  dstSep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j)
  frame : ∀ q, c.outside q → v.V q = c.init.V q

variable {E : Env} {base : BitVec 64} {c : Call} {i : Nat} {t u : StateSnap}

def setupAttempt (base : BitVec 64) (t : StateSnap) := block6_out base t.g t.sp t.fl t.V

theorem attemptPre (base : BitVec 64) (a : Start E c) (h : Generated c i t) :
    AttemptArgs c (c.a.nonce i) (setupAttempt base t) := by
  let v := setupAttempt base t
  obtain ⟨d,k,m,n⟩ := attemptArgs base t.g t.sp t.fl t.V
  have sp : v.sp = c.sp := h.sp
  have dst : v.g[0] = c.sp + 4#64 := d.trans (congrArg (· + 4#64) h.sp)
  have key : v.g[1] = c.init.g[1] := k.trans h.key
  have msg : v.g[2] = c.init.g[2] := m.trans h.msg
  have src : v.g[3] = c.sp + 72#64 := n.trans (congrArg (· + 72#64) h.sp)
  refine ⟨sp,dst,key,msg,src,?_,?_,?_,?_,?_,?_,?_,h.frame⟩
  · rw [show v.g[1] = t.g[21] from k]; exact h.keyBytes a
  · rw [show v.g[2] = t.g[20] from m]; exact h.msgBytes a
  · rw [src]; exact h.data
  · intro j hj
    rw [sp,key,dst]
    exact ⟨outsideBeyond (a.keySep j hj),outsideAway (a.keySep j hj) (i := 4) (by decide)⟩
  · intro j hj
    rw [sp,msg,dst]
    exact ⟨outsideBeyond (a.msgSep j hj),outsideAway (a.msgSep j hj) (i := 4) (by decide)⟩
  · intro j hj
    rw [sp,src,dst,BitVec.add_assoc,← BitVec.ofNat_add]
    refine ⟨localBeyond (by omega),?_⟩
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [sp,dst,BitVec.add_assoc,← BitVec.ofNat_add]
    exact localBeyond (by omega)

theorem attemptPost (base : BitVec 64) (a : Start E c) (h : Generated c i t)
    (post : AttemptPost c.es c.a (c.a.nonce i) (setupAttempt base t) u) : Tried c i u := by
  have pre := attemptPre base a h
  have rd := attemptRegs base t.g t.sp t.fl t.V
  have restored : Restored t u :=
    ⟨post.sp,fun j lo hi => (post.regs j lo hi).trans (rd j lo)⟩
  refine ⟨h.toStable.after restored ?_,h.keyOK,?_,?_,?_⟩
  · intro q hb hq
    apply post.frame q hb
    rw [pre.dst,← h.sp]
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at hq ⊢
    omega
  · rw [show u.g[22] = t.g[22] from restored.regs 22 (by decide) (by decide)]
    exact h.count
  · intro j
    rw [post.frame _ _ _]
    · exact h.state j
    · rw [pre.sp,BitVec.add_assoc,← BitVec.ofNat_add]; exact localBeyond (by omega)
    · rw [pre.dst]
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
  · obtain ⟨res,buf,ok⟩ := post.result
    exact ⟨res,Eq.mp (congrArg (fun p => SHA.Buffer u.V p res) pre.dst) buf,ok⟩

theorem attempt (im : Image E base) (a : Start E c)
    (site : ∀ nonce v, AttemptArgs c nonce v → AttemptCall E (pcAt base 35) c.s₀ c.es c.a nonce v) :
    Contract E (pcAt base 31) (pcAt base 36)
      (holds c.s₀ (Generated c i)) (holds c.s₀ (Tried c i)) := by
  apply fromHolds
  intro v h
  have call := site _ _ (attemptPre base a h)
  unfold AttemptCall at call
  rw [show pcAt base 35 + 4#64 = pcAt base 36 by unfold pcAt; bv_omega] at call
  refine Contract.seq (block6 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code ⟨trivial⟩)
    (Contract.conseq (fun _ p => p) call ?_)
  rintro z ⟨w,post,hw⟩
  exact ⟨w,attemptPost base a h post,hw⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
