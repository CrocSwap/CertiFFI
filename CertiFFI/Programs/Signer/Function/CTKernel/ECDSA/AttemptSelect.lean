/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmovBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptScalar

/-! Conditional selection of low s. Track both stores and all untouched bytes. -/
open IsaWitness.Release.Export.KitL1 (logicalImmG onGpr)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A.Select
open CertiFFI.Card Walk Walk.OpStep Walk.Region Walk.WordResult
open CertiFFI.Card.Rules.Release.Export KitL1
open CertiFFI.Math.Limbs4 Scalar Scalar.Math Scalar.SnapEval Scalar.SimStep Scalar.CondSubN
open V (Reads)
open Gen.CtScCmovBlocks
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem orReg (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨1, 0, rm, 0, rn, rd⟩) (onGpr g)).1 =
    g[rn.toNat]'ln ||| g[rm.toNat]'lm := by
  unfold LogicalShift.result LogicalShift.Orr.operands
  simp only [↓reduceIte, AddSubShift.rd64, onGpr,
    Nat.ne_of_lt ln, Nat.ne_of_lt lm, Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm,
    Option.getD_some, LogicalShift.value, AddSubShift.decShift,
    AddSubImm.opnd2, VariableShift.shift, LogicalImm.applyOp, Bool.false_eq_true]
  change g[rn.toNat]'ln ||| (g[rm.toNat]'lm <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero]

theorem andReg (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (ln : rn.toNat < 31) (lm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands ⟨1, 0, rm, 0, rn, rd⟩) (onGpr g)).1 =
    g[rn.toNat]'ln &&& g[rm.toNat]'lm := andShiftG_val g rn rm rd ln lm

theorem negReg (g : Vector (BitVec 64) 31) :
    (AddSubShift.result false true ⟨1, 0, 8, 0, 31, 12⟩ (onGpr g)).1 = 0#64 - g[8] :=
  subShiftG_xzr_val g 8 12 (by decide)

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (r a : Limbs4)

theorem data :
    (block0_out base g sp fl V a.d0 a.d1 r.d0 r.d1 r.d2 r.d3 a.d2 a.d3).V =
      CtScMul.patchLimbs4 V g[0] (scCmov r a g[2]) := by
  have mask : (g[2] &&& 1#64) - 1#64 = ~~~(0#64 - (g[2] &&& 1#64)) := by bv_omega
  have and1 (u : Vector (BitVec 64) 31) :
      Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND 2#5
        ((LogicalImm.masks (⟨1, 1, 0, 0, 2, 8⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 u) 64 =
        u[2] &&& 1#64 := andImm1G_val u 2 8 (by decide) (by decide +kernel)
  have minus := fun (u : Vector (BitVec 64) 31) => EC.subImm_gpr_val (pcAt base 4) sp u 8 8 1 (by decide)
  have one : BitVec.ofNat 64 (1 : BitVec 12).toNat = 1#64 := rfl
  have idx8 : (8 : BitVec 5).toNat = 8 := rfl
  have idx9 : (9 : BitVec 5).toNat = 9 := rfl
  have idx10 : (10 : BitVec 5).toNat = 10 := rfl
  have idx11 : (11 : BitVec 5).toNat = 11 := rfl
  have idx12 : (12 : BitVec 5).toNat = 12 := rfl
  have idx13 : (13 : BitVec 5).toNat = 13 := rfl
  have idx14 : (14 : BitVec 5).toNat = 14 := rfl
  have idx15 : (15 : BitVec 5).toNat = 15 := rfl
  have idx16 : (16 : BitVec 5).toNat = 16 := rfl
  have idxAnd : ∀ f : LogicalShift.And.Fields, (LogicalShift.And.operands f).Rd = f.Rd := by intro f; rfl
  have idxOr : ∀ f : LogicalShift.Orr.Fields, (LogicalShift.Orr.operands f).Rd = f.Rd := by intro f; rfl
  simp (disch := decide) only [block0_out,show (0#5).toNat = 0 from rfl,show (8#5).toNat = 8 from rfl,show (9#5).toNat = 9 from rfl,show (10#5).toNat = 10 from rfl,b0_V_21,b0_V_14,baseOf_gpr,storeData64_onGpr]
  simp (disch := decide) only [b0_g_20,idxOr,idx8,idx10,gpr_set_eq,gpr_set_ne,orReg]
  simp (disch := decide) only [b0_g_19,idxAnd,idx10,idx12,idx16,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_18,idxOr,idx9,idx10,gpr_set_eq,gpr_set_ne,orReg]
  simp (disch := decide) only [b0_g_17,idxAnd,idx10,idx12,idx13,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_16,idxAnd,idx8,idx15,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_15,idxAnd,idx8,idx9,idx14,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_13,idxOr,idx10,idx11,gpr_set_eq,gpr_set_ne,orReg]
  simp (disch := decide) only [b0_g_12,gpr_set_eq,gpr_set_ne]
  simp (disch := decide) only [b0_g_11,idxAnd,idx11,idx12,idx13,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_10,idxAnd,idx8,idx10,idx11,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_9,idxOr,idx9,idx10,gpr_set_eq,gpr_set_ne,orReg]
  simp (disch := decide) only [b0_g_8,idxAnd,idx8,idx10,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_7,idxAnd,idx9,idx12,gpr_set_eq,gpr_set_ne,andReg]
  simp (disch := decide) only [b0_g_6,gpr_set_eq,gpr_set_ne]
  simp (disch := decide) only [b0_g_5,idx8,gpr_set_eq,gpr_set_ne,minus]
  simp (disch := decide) only [b0_g_4,gpr_set_eq,gpr_set_ne,negReg]
  simp (disch := decide) only [b0_g_3,gpr_set_eq,gpr_set_ne]
  simp (disch := decide) only [b0_g_2,gpr_set_eq,gpr_set_ne,and1]
  simp (disch := decide) only [b0_g_1,gpr_set_eq,gpr_set_ne]
  simp only [one,mask,BitVec.or_comm,scCmov,CtScMul.patchLimbs4]
  rw [show LoadStore.StpOffset.offset ⟨1,0,10,0,9⟩ = 0#64 by decide +kernel,BitVec.add_zero]
  rfl

private theorem skip {u : Vector (BitVec 64) 31} {d i : Nat} {x : BitVec 64}
    (hi : i < 31) (lo : 19 ≤ i) (small : d ≤ 16) :
    (u.setIfInBounds d x)[i]'hi = u[i]'hi := gpr_set_ne hi (by omega)

theorem saved (i : Nat) (hi : i < 31) (lo : 19 ≤ i) :
    (block0_out base g sp fl V a.d0 a.d1 r.d0 r.d1 r.d2 r.d3 a.d2 a.d3).g[i] = g[i] := by
  simp (disch := first | assumption | decide) only [block0_out,b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16,b0_g_15,b0_g_13,b0_g_12,b0_g_11,b0_g_10,b0_g_9,b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,b0_g_1,skip]

theorem access {E : Env} {s : State} (rr : Reads s V g[0] r) (ra : Reads s V g[1] a)
    (out : CtScInv.Output E s g[0]) :
    Block0Ok E s base g sp fl V a.d0 a.d1 r.d0 r.d1 r.d2 r.d3 a.d2 a.d3 := by
  have o1 : LoadStore.LdpOffset.offset ⟨1,0,13,1,9⟩ = 0#64 := by decide +kernel
  have o2 : LoadStore.LdpOffset.offset ⟨1,0,11,0,10⟩ = 0#64 := by decide +kernel
  have o3 : LoadStore.StpOffset.offset ⟨1,0,10,0,9⟩ = 0#64 := by decide +kernel
  constructor <;>
    simp (disch := decide) only [baseOf_gpr,b0_g_20,b0_g_19,b0_g_18,b0_g_17,b0_g_16,b0_g_15,b0_g_13,b0_g_12,b0_g_11,b0_g_10,b0_g_9,b0_g_8,b0_g_7,b0_g_6,b0_g_5,b0_g_4,b0_g_3,b0_g_2,b0_g_1,gpr_set_ne,o1,o2,o3,BitVec.add_zero]
  · exact ra.lo
  · exact rr.lo
  · exact rr.hi
  · exact ra.hi
  · exact out.lo
  · exact out.al
  · exact out.hi
  · exact out.ah

theorem contract {E : Env} {s : State} (good : E.Safe) (det : CodeDet E.code)
    (hcode : CodeAt E base) (rr : Reads s V g[0] r) (ra : Reads s V g[1] a)
    (out : CtScInv.Output E s g[0]) :
    ∃ z : Vector (BitVec 64) 31, (∀ i (hi : i < 31), 19 ≤ i → z[i] = g[i]) ∧
      Contract E (pcAt base 0) (pcAt base 21) (atState s g sp fl V)
        (atState s z sp fl (CtScMul.patchLimbs4 V g[0] (scCmov r a g[2]))) := by
  have h := block0 E good det s base g sp fl V _ _ _ _ _ _ _ _ hcode
    (access base g sp fl V r a rr ra out)
  refine ⟨_,saved base g sp fl V r a,?_⟩
  rw [← data base g sp fl V r a]
  exact h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A.Select
end

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Card Walk Walk.CalleeFrame Walk.OpStep Walk.Region Walk.WordResult
open CertiFFI.Math.Limbs4 Scalar.Math Gen.CtEcdsaAttemptBlocks
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1800000

structure Selection (E : Env) (base sc : BitVec 64) : Prop where
  code : Gen.CtScCmovBlocks.CodeAt E sc
  link : ∃ w imm, BlSite E (pcAt base 75) (Gen.CtScCmovBlocks.pcAt sc 0) w imm

theorem selectCall {E : Env} {s : State} {base sc : BitVec 64} {t : StateSnap} {r a : Limbs4}
    (im : Code E base) (ar : Selection E base sc) (stack : ByteBudget E s t.sp 496)
    (dst : t.g[0] = t.sp + 232#64) (src : t.g[1] = t.sp + 200#64)
    (rr : V.Reads s t.V (t.sp + 232#64) r) (ra : V.Reads s t.V (t.sp + 200#64) a) :
    ∃ u, Contract E (pcAt base 75) (pcAt base 76) (atSnap s t) (atSnap s u) ∧
      V.Written s t 232 (scCmov r a t.g[2]) u := by
  obtain ⟨_,_,link⟩ := ar.link
  let g := t.g.setIfInBounds 30 (pcAt base 75 + 4#64)
  have x0 : g[0] = t.sp + 232#64 := by simp [g,dst]
  have x1 : g[1] = t.sp + 200#64 := by simp [g,src]
  have x2 : g[2] = t.g[2] := by simp [g]
  obtain ⟨z,saved,body⟩ := Select.contract sc g t.sp none t.V r a im.good im.det ar.code
    (by rw [x0]; exact rr) (by rw [x1]; exact ra)
    (by rw [x0]; exact scalarOutput stack 29 (by decide))
  have lr := saved 30 (by decide) (by decide)
  rw [show g[30] = pcAt base 76 by rw [nextPC base 75]; simp [g]] at lr
  have ret : RetSite E (Gen.CtScCmovBlocks.pcAt sc 21) (pcAt base 76) :=
    ⟨ar.code 21 (by decide),im.code.2 76 (by decide),im.low 76 (by decide)⟩
  have full := Scalar.retSnap im.good im.det body ret lr
  have run := Scalar.callSnap (fl := t.fl) (g := t.g) im.good im.det link (nextPC base 75).symm full
  rw [x0,x2] at run
  refine ⟨⟨z,t.sp,none,_⟩,run,V.writeResult (t := t)
    (u := ⟨z,t.sp,none,Scalar.CtScMul.patchLimbs4 t.V (t.sp + 232#64) (scCmov r a t.g[2])⟩)
    ⟨rfl,?_⟩ stack 0 232 (by decide) (by decide)
    (scCmov r a t.g[2]) t.V (fun _ _ => rfl) rfl⟩
  · intro j lo hi
    simpa (disch := omega) [g] using saved j.val j.isLt lo

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
