/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPoints
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyBytes

/-! Serialize the affine x-coordinate at word 38. The field normalization call is discharged by the FE link theorem. -/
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

open V (disjoint)
open EC CertiFFI.Math.WeierstrassJac FE
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitMem
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000

structure Serialization (E : Env) (base fe : BitVec 64) : Prop where
  code : ∀ i < Gen.CtFeToBytes.count, i ≠ 10 →
    E.code (Gen.CtFeToBytesWalk.pcAt fe i) (Gen.CtFeToBytes.words i)
  norm : ∃ w imm, BlSite E (Gen.CtFeToBytesWalk.pcAt fe 10) (Gen.CtFeNormWalk.pcAt fe 0) w imm
  link : ∃ imm, Link E (pcAt base 38) (Gen.CtFeToBytesWalk.pcAt fe 0) imm

open V (Effect Reads Octets encoded Imported)

structure Serialized (s : State) (t : StateSnap) (x : Limbs4) (u : StateSnap) : Prop
    extends Effect t 0 32 u where
  bytes : ScalarBuffer s u.V (u.sp + 0#64) (encoded x)

variable {E : Env} {base b fe : BitVec 64} {s : State} {v t : StateSnap} {x : Limbs4}

theorem serialize (im : Code E base) (field : FieldImage E fe)
    (site : Serialization E base fe) (access : AttemptAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 0#64) (src : t.g[1] = t.sp + 32#64)
    (rd : Reads s t.V (t.sp + 32#64) x) :
    Contract E (pcAt base 38) (pcAt base 39) (atSnap s t) (holds s (Serialized s t x)) := by
  refine pointCall (i := 38) (k := 0) (n := 32) (depth := 64)
    (R := fun u => Bytes32MemAt u (t.sp + 0#64) (feToBytes x)) im (by decide) site.link
    ⟨_,site.code 0 (by decide) (by decide)⟩ (by decide) (by decide) ?_ ?_
  · intro z st atZ
    obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
    rw [gprAt_eq_getElem (by decide)] at h0 h1 lr
    have stack := carryBudget (live.stack access) st.1
    have child := carryBudget (live.nested access 64 203 (by decide)) st.1
    have data := fieldSlot stack 0 (by decide)
    have input := (fieldSlot stack 4 (by decide)).1
    have out : ToBytesOutAccess E z (t.sp + 0#64) := ⟨data.1,data.2.toFeWriteAccess⟩
    have buffer : Stack64Access E z (t.sp - 64#64) :=
      ⟨child.toStackBudget,(child.write 48 8 (by decide)).access⟩
    obtain ⟨w,imm,bl⟩ := site.norm
    have low := im.good.low _ _ (site.code 11 (by decide) (by decide))
    have run := ct_fe_to_bytes_linked E im.good im.det fe fe (pcAt base 39)
      (t.sp + 0#64) (t.sp + 32#64) (t.sp - 64#64) x w imm z lr site.code field.norm bl
      (by omega) (im.code.2 39 (by decide)) (im.low 39 (by decide))
      (fun j hj => outsideFoot child.low (untagged_of_inRange input.low ⟨j,hj,rfl⟩)
        (disjoint t.sp 32 32 64 (by decide) (by decide) _ ⟨j,hj,rfl⟩))
      (fun j hj => outsideFoot out.r.low (untagged_of_inRange child.low ⟨j,hj,rfl⟩)
        (fun h => disjoint t.sp 0 32 64 (by decide) (by decide) _ h ⟨j,hj,rfl⟩))
    have pre : ToBytesState E (t.sp + 0#64) (t.sp + 32#64) (t.sp - 64#64) x z z 0 :=
      ⟨h0.trans dst,h1.trans src,by rw [sp]; bv_omega,fun _ _ _ => rfl,buffer,input,out,
        rd.actual (t := linked (pcAt base 38) t) st,fun _ _ => rfl⟩
    obtain ⟨n,u,r,atU,post⟩ := run z atZ pre
    change u.regs.SP_EL0 = t.sp - 64#64 + 64#64 ∧ _ at post
    obtain ⟨usp,regs,mem,_,_,agree⟩ := post
    refine ⟨n,u,r,atU,mem,⟨?_,by rw [usp,sp]; bv_omega⟩,?_⟩
    · intro i lo hi
      rw [gprAt_eq_getElem (by omega),gprAt_eq_getElem (by omega)]
      exact regs i (by omega) lo
    · intro q h
      exact agree q h.1.low (outsideFoot out.r.low h.1 h.2.1) (outsideFoot child.low h.1 h.2.2)
  · intro u w hw eff mem
    have access := (fieldSlot (live.stack access) 0 (by decide)).1
    refine ⟨eff,?_⟩
    rw [eff.sp]
    refine ⟨?_,access.normal,access.low⟩
    intro i hi
    rw [← el0ReadByte_of_atState hw (untagged_of_inRange access.low ⟨i,hi,rfl⟩)]
    simpa only [encoded,Vector.getElem_ofFn] using mem i hi

structure Imports (E : Env) (base sc : BitVec 64) : Prop where
  code : Gen.CtScFromBytesBlocks.CodeAt E sc
  link : ∀ i : Nat, i = 12 ∨ i = 16 ∨ i = 20 ∨ i = 41 →
    ∃ w imm, BlSite E (pcAt base i) (Gen.CtScFromBytesBlocks.pcAt sc 0) w imm

variable {sc : BitVec 64}

theorem importAt (im : Code E base) (sites : Imports E base sc)
    (i : Nat) (site : i = 12 ∨ i = 16 ∨ i = 20 ∨ i = 41)
    (stack : ByteBudget E s t.sp 496) (k : Nat) (fit : 8*k+32 ≤ 496)
    (dst : t.g[0] = t.sp + BitVec.ofNat 64 (8*k))
    (bs : Octets) (src : ScalarBuffer s t.V t.g[1] bs) :
    ∃ u : StateSnap, Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (atSnap s u) ∧
      Imported t (t.sp + BitVec.ofNat 64 (8*k)) bs u := by
  have small : i+1 < Gen.CtEcdsaAttempt.count := by unfold Gen.CtEcdsaAttempt.count; omega
  have ret : RetSite E (Gen.CtScFromBytesBlocks.pcAt sc 40) (pcAt base (i+1)) :=
    ⟨sites.code 40 (by decide),im.code.2 _ small,im.low _ small⟩
  rw [nextPC] at ret ⊢
  have off : t.sp + BitVec.ofNat 64 (8*k) + 16#64 = t.sp + BitVec.ofNat 64 (8*(k+2)) := by
    rw [BitVec.add_assoc,show 8*(k+2) = 8*k+16 by omega,BitVec.ofNat_add]
  obtain ⟨u,call,ov,sp,mem,regs⟩ := importScalar im.good im.det t bs sites.code
    (sites.link i site) ret dst rfl src (stack.write _ _ (by omega)) (stack.align8_at k)
    (by rw [off]; exact stack.write _ _ (by omega)) (by rw [off]; exact stack.align8_at (k+2))
  exact ⟨u,call,⟨⟨sp,fun j lo hi => regs j.val hi lo⟩,mem,ov⟩⟩

theorem bytesArgs (base : BitVec 64) (t : StateSnap) :
    let u := block7_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 0#64 ∧ u.g[1] = u.sp + 32#64 := by
  dsimp only [block7_out]
  constructor
  · unfold b7_g_38 b7_g_37
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide),addImm_sp_val (pcAt base 36) _ _ 0 0]
    rfl
  · unfold b7_g_38
    rw [getElem_setIfInBounds_eq _ (by decide),addImm_sp_val (pcAt base 37) _ _ 1 32]
    rfl

theorem rArgs (base : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block8_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 264#64 ∧ u.g[1] = u.sp + 0#64 := by
  dsimp only [block8_out]
  constructor
  · unfold b8_g_41 b8_g_40
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide),subImm_gpr_val (pcAt base 39) _ _ 0 29 136 (by decide)]
    change t.g[29] - 136#64 = _
    rw [fp]; bv_omega
  · unfold b8_g_41
    rw [getElem_setIfInBounds_eq _ (by decide),addImm_sp_val (pcAt base 40) _ _ 1 0]
    rfl

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
