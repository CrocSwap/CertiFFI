/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyOps

/-! Serialize the affine x-coordinate at word 75. The field normalization call is discharged by the FE link theorem. -/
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
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

open EC CertiFFI.Math.WeierstrassJac FE
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitMem
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000

structure Serialization (E : Env) (base fe : BitVec 64) : Prop where
  code : ∀ i < Gen.CtFeToBytes.count, i ≠ 10 →
    E.code (Gen.CtFeToBytesWalk.pcAt fe i) (Gen.CtFeToBytes.words i)
  norm : ∃ w imm, BlSite E (Gen.CtFeToBytesWalk.pcAt fe 10) (Gen.CtFeNormWalk.pcAt fe 0) w imm
  link : ∃ imm, Link E (pcAt base 75) (Gen.CtFeToBytesWalk.pcAt fe 0) imm

def encoded (x : Limbs4) : Octets := Vector.ofFn fun i => feToBytes x i.val

structure Serialized (s : State) (t : StateSnap) (x : Limbs4) (u : StateSnap) : Prop
    extends Effect t 8 32 u where
  bytes : ScalarBuffer s u.V (u.sp + 8#64) (encoded x)

variable {E : Env} {base b fe : BitVec 64} {s : State} {v t : StateSnap} {x : Limbs4}

theorem serialize (im : Code E base) (field : FieldImage E fe)
    (site : Serialization E base fe) (access : VerifyAccess E s v) (live : Live s v t)
    (dst : t.g[0] = t.sp + 8#64) (src : t.g[1] = t.sp + 40#64)
    (rd : Reads s t.V (t.sp + 40#64) x) :
    Contract E (pcAt base 75) (pcAt base 76) (atSnap s t) (holds s (Serialized s t x)) := by
  refine pointCall (i := 75) (k := 8) (n := 32) (depth := 64)
    (R := fun u => Bytes32MemAt u (t.sp + 8#64) (feToBytes x)) im (by decide) site.link
    ⟨_,site.code 0 (by decide) (by decide)⟩ (by decide) (by decide) ?_ ?_
  · intro z st atZ
    obtain ⟨h0,h1,_,lr,sp⟩ := linkRegs st
    rw [gprAt_eq_getElem (by decide)] at h0 h1 lr
    have stack := carryBudget (live.stack access) st.1
    have child := carryBudget (live.nested access 64 203 (by decide)) st.1
    have data := fieldSlot stack 1 (by decide)
    have input := (fieldSlot stack 5 (by decide)).1
    have out : ToBytesOutAccess E z (t.sp + 8#64) := ⟨data.1,data.2.toFeWriteAccess⟩
    have buffer : Stack64Access E z (t.sp - 64#64) :=
      ⟨child.toStackBudget,(child.write 48 8 (by decide)).access⟩
    obtain ⟨w,imm,bl⟩ := site.norm
    have low := im.good.low _ _ (site.code 11 (by decide) (by decide))
    have run := ct_fe_to_bytes_linked E im.good im.det fe fe (pcAt base 76)
      (t.sp + 8#64) (t.sp + 40#64) (t.sp - 64#64) x w imm z lr site.code field.norm bl
      (by omega) (im.code.2 76 (by decide)) (im.low 76 (by decide))
      (fun j hj => outsideFoot child.low (untagged_of_inRange input.low ⟨j,hj,rfl⟩)
        (disjoint t.sp 40 32 64 (by decide) (by decide) _ ⟨j,hj,rfl⟩))
      (fun j hj => outsideFoot out.r.low (untagged_of_inRange child.low ⟨j,hj,rfl⟩)
        (fun h => disjoint t.sp 8 32 64 (by decide) (by decide) _ h ⟨j,hj,rfl⟩))
    have pre : ToBytesState E (t.sp + 8#64) (t.sp + 40#64) (t.sp - 64#64) x z z 0 :=
      ⟨h0.trans dst,h1.trans src,by rw [sp]; bv_omega,fun _ _ _ => rfl,buffer,input,out,
        rd.actual (t := linked (pcAt base 75) t) st,fun _ _ => rfl⟩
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
    have access := (fieldSlot (live.stack access) 1 (by decide)).1
    refine ⟨eff,?_⟩
    rw [eff.sp]
    refine ⟨?_,access.normal,access.low⟩
    intro i hi
    rw [← el0ReadByte_of_atState hw (untagged_of_inRange access.low ⟨i,hi,rfl⟩)]
    simpa only [encoded,Vector.getElem_ofFn] using mem i hi

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
