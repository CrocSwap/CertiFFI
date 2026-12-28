/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptFrame
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Join the key, nonce and message imports. Keep the overflow bits for the validity check. -/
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

theorem Live.sourceAt {p : BitVec 64} {bs : Octets} (h : Live s v t)
    (src : ScalarBuffer s v.V p bs) (sep : ∀ j, j < 32 → beyond v.sp (p + BitVec.ofNat 64 j)) :
    ScalarBuffer s t.V p bs :=
  ⟨fun j hj => (h.frame _ (sep j hj)).trans (src.bytes j hj),src.normal,src.low⟩

theorem importSlot (im : Code E base) (sites : Imports E base sc)
    (access : AttemptAccess E s v) (h : Frame s v t)
    (i : Nat) (site : i = 12 ∨ i = 16 ∨ i = 20 ∨ i = 41)
    (k : Nat) (fit : 8*k+32 ≤ 400) (dst : t.g[0] = t.sp + BitVec.ofNat 64 (8*k))
    (bs : Octets) (buf : ScalarBuffer s t.V t.g[1] bs) :
    ∃ u, Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (atSnap s u) ∧
      Frame s v u ∧ Written s t (8*k) (scFromBytes bs).1 u ∧ u.g[0] = (scFromBytes bs).2 := by
  have stack := h.toLive.stack access
  obtain ⟨u,run,r⟩ := importAt im sites i site stack k (by omega) dst bs buf
  have e := writeResult (t := t) (u := u) r.toRestored stack 0 (8*k) (by decide) (by omega)
    (scFromBytes bs).1 t.V (fun _ _ => rfl) r.mem
  exact ⟨u,run,h.after e.toEffect fit,e,r.value⟩

theorem setup13 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 13) (pcAt base 16) (atSnap s t) (atSnap s u) ∧
      Frame s v u ∧ u.sp = t.sp ∧ u.V = t.V ∧ u.g[0] = u.sp + 296#64 ∧
      u.g[1] = t.g[20] ∧ u.g[22] = t.g[0] ∧ u.g[21] = t.g[21] := by
  refine ⟨block1_out base t.g t.sp t.fl t.V,
    block1 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,?_,rfl,rfl,?_⟩
  · refine ⟨⟨h.sp,h.frame⟩,?_,?_,h.saves⟩ <;>
      simp (disch := decide) [block1_out,b1_g_16,b1_g_15,b1_g_14,LogicalShift.Orr.operands,h.fp,h.out]
  · have rd (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g t.sp 0#4) = g[29] := rfl
    simp (disch := decide) [block1_out,b1_g_16,b1_g_15,b1_g_14,LogicalShift.Orr.operands,
      moveX,read64,IsaWitness.Release.Export.KitL1.addSubImmU_val64,rd,h.fp]
    change t.sp + 400#64 - 104#64 = _; bv_omega

theorem setup17 (im : Code E base) (h : Frame s v t) :
    ∃ u, Contract E (pcAt base 17) (pcAt base 20) (atSnap s t) (atSnap s u) ∧
      Frame s v u ∧ u.sp = t.sp ∧ u.V = t.V ∧ u.g[0] = u.sp + 328#64 ∧
      u.g[1] = t.g[21] ∧ u.g[20] = t.g[0] ∧ u.g[22] = t.g[22] := by
  refine ⟨block2_out base t.g t.sp t.fl t.V,
    block2 E im.good im.det s base t.g t.sp t.fl t.V im.code ⟨trivial⟩,?_,rfl,rfl,?_⟩
  · refine ⟨⟨h.sp,h.frame⟩,?_,?_,h.saves⟩ <;>
      simp (disch := decide) [block2_out,b2_g_20,b2_g_19,b2_g_18,LogicalShift.Orr.operands,h.fp,h.out]
  · have rd (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g t.sp 0#4) = g[29] := rfl
    simp (disch := decide) [block2_out,b2_g_20,b2_g_19,b2_g_18,LogicalShift.Orr.operands,
      moveX,read64,IsaWitness.Release.Export.KitL1.addSubImmU_val64,rd,h.fp]
    change t.sp + 400#64 - 72#64 = _; bv_omega

def input (b : Bytes 32) := part b 0 (by decide)

structure Decoded (s : State) (v : StateSnap) (d k m : Octets) (u : StateSnap) : Prop where
  frame : Frame s v u
  keyFlag : u.g[22] = (scFromBytes d).2
  nonceFlag : u.g[20] = (scFromBytes k).2
  key : Reads s u.V (u.sp + 360#64) (scFromBytes d).1
  nonce : Reads s u.V (u.sp + 296#64) (scFromBytes k).1
  msg : Reads s u.V (u.sp + 328#64) (scFromBytes m).1

theorem decode {c : Call} {b : Bytes 32}
    (im : Code E base) (sites : Imports E base sc)
    (access : AttemptAccess E c.s₀ v) (args : AttemptArgs c b v) :
    ∃ u, Contract E (pcAt base 0) (pcAt base 21) (atSnap c.s₀ v) (atSnap c.s₀ u) ∧
      Decoded c.s₀ v (input c.a.sk) (input b) (input c.a.msg) u := by
  obtain ⟨r0,f0,d0,p0,n0,m0⟩ := entry im access
  have key : ScalarBuffer c.s₀ v.V v.g[1] (input c.a.sk) := by
    simpa [input] using source access.key args.skBytes 0 (by decide)
  have nonce : ScalarBuffer c.s₀ v.V v.g[3] (input b) := by
    simpa [input] using source access.nonce args.nonceBytes 0 (by decide)
  have msg : ScalarBuffer c.s₀ v.V v.g[2] (input c.a.msg) := by
    simpa [input] using source access.msg args.msgBytes 0 (by decide)
  obtain ⟨a,r1,fa,wa,ovd⟩ := importSlot im sites access f0 12 (by decide) 45 (by decide)
    d0 (input c.a.sk) (by rw [p0]; exact f0.toLive.sourceAt key (fun j hj => (args.keySep j hj).1))
  obtain ⟨t,r2,ft,st,vt,dt,pt,od,mt⟩ := setup13 im fa
  have nt : t.g[1] = v.g[3] := pt.trans ((wa.regs 20 (by decide) (by decide)).trans n0)
  have keyT : Reads c.s₀ t.V (t.sp + 360#64) (scFromBytes (input c.a.sk)).1 := by
    rw [vt,st,wa.sp]; exact wa.result
  obtain ⟨y,r3,fy,wy,ovk⟩ := importSlot im sites access ft 16 (by decide) 37 (by decide)
    dt (input b) (by rw [nt]; exact ft.toLive.sourceAt nonce (fun j hj => (args.nonceSep j hj).1))
  obtain ⟨z,r4,fz,sz,vz,dz,pz,ok,oz⟩ := setup17 im fy
  have mz : z.g[1] = v.g[2] := pz.trans ((wy.regs 21 (by decide) (by decide)).trans
    (mt.trans ((wa.regs 21 (by decide) (by decide)).trans m0)))
  have keyZ : Reads c.s₀ z.V (z.sp + 360#64) (scFromBytes (input c.a.sk)).1 := by
    rw [vz,sz]; exact wy.toEffect.move 360 (by decide) (by decide) keyT
  have nonceZ : Reads c.s₀ z.V (z.sp + 296#64) (scFromBytes (input b)).1 := by
    rw [vz,sz,wy.sp]; exact wy.result
  obtain ⟨u,r5,fu,wu,_⟩ := importSlot im sites access fz 20 (by decide) 41 (by decide)
    dz (input c.a.msg) (by rw [mz]; exact fz.toLive.sourceAt msg (fun j hj => (args.msgSep j hj).1))
  refine ⟨u,((((r0.seq r1).seq r2).seq r3).seq r4).seq r5,fu,?_,?_,?_,?_,?_⟩
  · exact (wu.regs 22 (by decide) (by decide)).trans (oz.trans
      ((wy.regs 22 (by decide) (by decide)).trans (od.trans ovd)))
  · exact (wu.regs 20 (by decide) (by decide)).trans (ok.trans ovk)
  · exact wu.toEffect.move 360 (by decide) (by decide) keyZ
  · exact wu.toEffect.move 296 (by decide) (by decide) nonceZ
  · rw [wu.sp]; exact wu.result

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
