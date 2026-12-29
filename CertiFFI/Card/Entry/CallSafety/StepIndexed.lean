/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunIndexed
public import CertiFFI.Card.Entry.CallSafety.SimdSteps

/-! One recorded step for vector LDR and STR with a register as offset. The address register stays as it is. -/
open IsaWitness.Release.Export.Walk.Simd (ldrRegShape)
open IsaWitness.Release.Export.SvebM1b (run_peek)
open IsaWitness.Std.Simd (KeepsControls bank)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize registerShift registerVectorProg)
open CertiFFI.Card.Walk.Region (Env)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

def ldrIndex (x : Snap) (f : SimdFpRegister.Ldr.Fields) (sz : VectorTransferSize) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind f.optionBits)
    (registerShift sz (f.scaleBit == 1#1)) (IsaWitness.Release.Export.KitL1.rd64G f.rm x.core.g)

theorem stepLdrVReg (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpRegister.Ldr.Fields)
    (cf : classifyForm w = some SimdFpRegister.Ldr.form)
    (enc : SimdFpRegister.Ldr.encode f = w)
    (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : SimdFpRegister.optionInvalid f.optionBits = false)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : BitVec (sz.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn + ldrIndex x f sz) sz.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rt d)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpRegister.Ldr.data rfl
    cf f enc _ _ _ (ldrRegShape f sz size valid) rfl ?_
  intro s a u site
  unfold registerVectorProg
  rw [run_peek]
  obtain ⟨z, run, er, em⟩ := IsaWitness.Release.Export.KitLoad.bumps_run IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites u
  rw [run]
  have index : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 f.rm u.regs =
      IsaWitness.Release.Export.KitL1.rd64G f.rm x.core.g := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [site.gpr]
    rfl
  rw [index]
  have next : TransferSite s₀ x s a z pc w SimdFpRegister.Ldr.form.seeIndex :=
    ⟨site.pre, site.ready, site.sep, site.exec, er.trans site.regs, em.trans site.mem,
      site.enabled.of_regs er, by rw [er]; exact site.idle, by rw [er]; exact site.gpr,
      by rw [er]; exact site.sp, by unfold bank; rw [er]; exact site.vec⟩
  exact next.load sz f.rn f.rt (fun b => b + ldrIndex x f sz) .offset 0#64 4578 4579 true stack d grant

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {s : State}

theorem ldrVReg (f : SimdFpRegister.Ldr.Fields) (h : Site plan E pc next (.vec (.ldrReg f)))
    (x : Simd.Snap) {sz : VectorTransferSize} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : SimdFpRegister.optionInvalid f.optionBits = false)
    (cf : classifyForm (Listing.Op.vec (.ldrReg f)).encode = some SimdFpRegister.Ldr.form)
    (stack : stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn + Simd.ldrIndex x f sz) sz.bytes 1)
    (perm : ReadOK s x.core.V (Simd.address x f.rn + Simd.ldrIndex x f sz) sz.bytes d) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rt d)) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.vec (.ldrReg f)) = .memory ⟨f.rn,0,sz.bytes,false,some (.extended f.rm f.optionBits
      (LdstKit.registerShift sz (f.scaleBit == 1#1)))⟩ := by
    simp only [shape, vecShape, valid, size, Bool.false_eq_true, ↓reduceIte]
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span ⟨rfl, d, perm⟩
    (Simd.stepLdrVReg h.good h.det h.code after c n h.step k x f cf rfl sz size valid stack d perm)

theorem strVReg (f : SimdFpRegister.Str.Fields) (h : Site plan E pc next (.strVReg f))
    (x : Simd.Snap) {sz : VectorTransferSize} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : SimdFpRegister.optionInvalid f.optionBits = false)
    (cf : classifyForm (Listing.Op.strVReg f).encode = some SimdFpRegister.Str.form)
    (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn + Simd.strIndex x f sz) sz.bytes 1)
    (perm : WriteNormalOK E s (Simd.address x f.rn + Simd.strIndex x f sz) sz.bytes) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withStore x sz f.rt (Simd.address x f.rn + Simd.strIndex x f sz))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.strVReg f) = .memory ⟨f.rn,0,sz.bytes,true,some (.extended f.rm f.optionBits
      (LdstKit.registerShift sz (f.scaleBit == 1#1)))⟩ := by
    simp only [shape, valid, size, Bool.false_eq_true, ↓reduceIte]
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span perm
    (Simd.stepStrVReg h.good h.det h.code after c n h.step k x f cf rfl sz size valid stack perm)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
