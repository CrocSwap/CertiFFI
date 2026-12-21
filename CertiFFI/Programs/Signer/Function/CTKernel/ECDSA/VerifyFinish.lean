/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyFrame

/-! Join the last scalar equality test to the return through the saved LR. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

theorem difference (x y : Limbs4) : (diff x y).val = 0 ↔ x.val = y.val := by
  constructor
  · intro h
    have eq := Limbs4.eq_of_val_eq (h.trans Limbs4.zero_val.symm)
    cases x; cases y
    simp [diff,Limbs4.zero] at eq
    obtain ⟨h0,h1,h2,h3⟩ := eq
    simp_all
  · intro h
    rw [Limbs4.eq_of_val_eq h]
    simp [diff,Limbs4.val]

structure Compare (s : State) (v : StateSnap) (x r : Limbs4) (inf flag : BitVec 64)
    (t : StateSnap) : Prop where
  live : Live s v t
  xmem : Reads s t.V (t.sp + 304#64) x
  rmem : Reads s t.V (t.sp + 336#64) r
  infinity : ReadOK s t.V (t.sp + 104#64) 8 inf
  valid : t.g[20] = flag
  one : t.g[21] = 1#64

variable {E : Env} {s : State} {base sc : BitVec 64} {v t : StateSnap} {c : Call}
  {x r : Limbs4} {inf : BitVec 64}

theorem xorStep (im : Code E base) (stack : ByteBudget E s t.sp 496)
    (fp : t.g[29] = t.sp + 432#64)
    (hx : Reads s t.V (t.sp + 304#64) x) (hr : Reads s t.V (t.sp + 336#64) r) :
    ∃ u, Contract E (pcAt base 79) (pcAt base 90) (atSnap s t) (atSnap s u) ∧
      Restored t u ∧ u.V = put t.V (t.sp + 304#64) (diff x r) ∧ u.g[0] = t.sp + 304#64 := by
  refine ⟨xorOut base t x r,?_,⟨by simp only [xorOut,block19_out],fun i lo _ => xorRegs base t x r i lo⟩,
    xorMem base t x r fp,xorArgs base t x r fp⟩
  exact xorRun base t x r im.good im.det im.code fp hx hr
    (stack.write 304 16 (by decide)) (stack.align8_at 38)
    (by rw [BitVec.add_assoc]; exact stack.write 320 16 (by decide))
    (by rw [BitVec.add_assoc]; exact stack.align8_at 40)

theorem finishBody {sig : Bytes 64} (im : Code E base) (tests : Tests E base sc)
    (a : VerifyAccess E c.s₀ v) {flag : BitVec 64}
    (h : Compare c.s₀ v x r inf flag t)
    (value : flag &&& ((if x.val = r.val then 1#64 else 0#64) &&& (1#64 - inf)) =
      if c.es.verifyKeyOk c.a.sk c.a.msg sig then 1#64 else 0#64) :
    Contract E (pcAt base 79) (finish base) (atSnap c.s₀ t)
      (holds c.s₀ (BeforeRet v (VerifyPost c.es c.a sig v))) := by
  have stack := h.live.stack a
  obtain ⟨u,run,rest,mem,dst⟩ := xorStep im stack h.live.fp h.xmem h.rmem
  have live : Live c.s₀ v u := h.live.write
    rest 304 (by decide) _ mem
  have rd : Reads c.s₀ u.V u.g[0] (diff x r) := by
    rw [dst,mem]
    exact putHere stack 304 (by decide) _ _
  refine Contract.seq run (Contract.seq (zeroCall im tests 90 (by decide) rd) (fromHolds ?_))
  intro z ret
  have endState : Live c.s₀ v z := live.step ret.sp
    (fun i lo hi => ret.regs i (by omega) (by omega))
    (fun j _ => by rw [ret.mem]) (fun q _ => by rw [ret.mem])
  have sp : z.sp = t.sp := ret.sp.trans rest.sp
  apply epilogue im endState.toEndState inf
  · rw [ret.mem,sp,mem]
    exact transfer h.infinity (putOther _ _ _ 304 104 8 (by decide) (by decide) (by decide))
  · rw [sp]; exact stack.align8_at 13
  · intro _
    rw [sp]
    simpa using stack.alignBits 0 (by decide)
  · have regs (i : Fin 31) (lo : 19 ≤ i.val) (hi : i.val < 30) : z.g[i.val] = t.g[i.val] :=
      (ret.regs i lo hi).trans (rest.regs i lo hi)
    have h20 : z.g[20] = flag := (regs 20 (by decide) (by decide)).trans h.valid
    have h21 : z.g[21] = 1#64 := (regs 21 (by decide) (by decide)).trans h.one
    simp only [h20,h21,ret.value,difference]
    exact value

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
