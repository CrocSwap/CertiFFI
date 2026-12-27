/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorStoreSite

/-! Single vector stores share a tagged memory access and project the low
bytes of the source before any base update. -/
open IsaWitness.Release.Export.SvebM1b (run_peek)
open IsaWitness.Std.Simd (KeepsControls bank singlePrefixRun)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorImmediateMode VectorPairAddressing
  signedVectorProg vectorImmediatePrefix storeVectorThen vectorPairExit registerShift registerVectorProg)
open CertiFFI.Card.Walk.Region (Env)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

def storeValue (x : Snap) (sz : VectorTransferSize) (rt : BitVec 5) : BitVec (sz.bytes * 8) :=
  (IsaWitness.Std.Simd.read x.v rt).extractLsb' 0 (sz.bytes * 8)

def withStore (x : Snap) (sz : VectorTransferSize) (rt : BitVec 5) (va : BitVec 64) : Snap :=
  { x with core.V := storeBytes x.core.V va sz.bytes (storeValue x sz rt) }

variable {s₀ s a u st : State} {x : Snap} {pc nextPC : BitVec 64}
  {w nextW : BitVec 32} {see : Int} {E : Env}

theorem TransferRegs.source (h : TransferRegs a st x) (sz : VectorTransferSize) (rt : BitVec 5) :
    IsaWitness.Forms.Impl.SimdReg.readV rt.toFin sz.bits st.regs = storeValue x sz rt := by
  have raw : IsaWitness.Forms.Impl.SimdReg.readV rt.toFin sz.bits st.regs =
      (st.regs._Z[rt.toFin]).extractLsb' 0 (sz.bytes * 8) := by cases sz <;> rfl
  have bound : sz.bytes * 8 ≤ 128 := by cases sz <;> decide
  rw [raw, storeValue, ← h.vec]
  unfold IsaWitness.Std.Simd.read bank
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    show i < 128 by omega]

private def storeBody (sz : VectorTransferSize) (rn rt : BitVec 5)
    (addr : BitVec 64 → BitVec 64) (mode : VectorPairAddressing) (off : BitVec 64)
    (i j : Nat) : Prog :=
  vectorImmediatePrefix i j .MemOp_STORE rn true fun acc base =>
    storeVectorThen sz rt.toFin (addr base) acc (vectorPairExit mode rn (base + off))

private theorem runStore (site : TransferSite s₀ x s a u pc w see)
    (sz : VectorTransferSize) (rn rt : BitVec 5)
    (addr : BitVec 64 → BitVec 64) (mode : VectorPairAddressing) (off : BitVec 64)
    (i j : Nat) (stack : OpStep.stackOK x.core.sp rn)
    (grant : WriteGrant E s₀ (addr (address x rn)) sz.bytes) :
    ∃ b, (storeBody sz rn rt addr mode off i j).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b
        (withBase (withStore x sz rt (addr (address x rn))) mode.writeback rn (address x rn + off)))
        a b := by
  let k := fun acc base => storeVectorThen sz rt.toFin (addr base) acc
    (vectorPairExit mode rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := singlePrefixRun i j .MemOp_STORE rn true k u site.enabled
    (site.spOk stack)
  obtain ⟨t, ht, regs, view⟩ := site.singleStore (elementWidth sz) grant er em true D
    (storeValue x sz rt)
  let y := withStore x sz rt (addr (address x rn))
  have next : TransferRegs a t y := ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle,
    regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := next.exit mode rn (address x rn + off)
  refine ⟨b, ?_, out.mid (view.finish mb (withBase_view y _ _ _))⟩
  change (vectorImmediatePrefix i j .MemOp_STORE rn true k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal rn st.regs = address x rn := by rw [er]; exact site.base rn
  rw [base]
  unfold k storeVectorThen
  rw [run_peek, (site.start.same er).source sz rt, run_call _ _ _ () t ht]
  exact he

def strVPostResult (x : Snap) (f : SimdFpImmediate.StrPost.Fields) (sz : VectorTransferSize) :
    Snap :=
  withBase (withStore x sz f.rt (address x f.rn)) true f.rn (address x f.rn + sign_extend f.imm 64)

open SimdFpImmediate in
private theorem strPostShape (f : StrPost.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    ∀ c ∈ StrPost.data.cases, BtiShape StrPost.form.seeIndex []
      (signedVectorProg .postIndexed sz false f.rn f.rt.toFin (sign_extend f.imm 64))
      (c.prog Rat f) := by
  have hp : immediateProg .postIndexed false f.rt f.rn f.imm
      (SimdFpUnsigned.transferSize f.high f.size) =
      signedVectorProg .postIndexed sz false f.rn f.rt.toFin (sign_extend f.imm 64) := by
    unfold immediateProg
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

theorem stepStrVPost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpImmediate.StrPost.Fields)
    (cf : classifyForm w = some SimdFpImmediate.StrPost.form)
    (enc : SimdFpImmediate.StrPost.encode f = w)
    (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (grant : WriteGrant E s₀ (address x f.rn) sz.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (strVPostResult x f sz)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpImmediate.StrPost.data rfl
    cf f enc _ _ _ (strPostShape f sz size)
    (withBase_flags (withStore x sz f.rt (address x f.rn)) _ _ _) ?_
  intro s a u site
  exact runStore site sz f.rn f.rt id .postIndexed (sign_extend f.imm 64)
    VectorImmediateMode.postIndexed.first VectorImmediateMode.postIndexed.second stack grant

def strIndex (x : Snap) (f : SimdFpRegister.Str.Fields) (sz : VectorTransferSize) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind f.optionBits)
    (registerShift sz (f.scaleBit == 1#1)) (KitL1.rd64G f.rm x.core.g)

def strVRegResult (x : Snap) (f : SimdFpRegister.Str.Fields) (sz : VectorTransferSize) : Snap :=
  withStore x sz f.rt (address x f.rn + strIndex x f sz)

open SimdFpRegister in
private theorem strRegShape (f : Str.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : optionInvalid f.optionBits = false) :
    ∀ c ∈ Str.data.cases, BtiShape Str.form.seeIndex []
      (registerVectorProg sz false f.rn f.rm f.rt.toFin
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind f.optionBits) (f.scaleBit == 1#1))
      (c.prog Rat f) := by
  have hp : registerProg false f.rn f.rm f.rt f.optionBits f.scaleBit
      (SimdFpUnsigned.transferSize f.high f.size) =
      registerVectorProg sz false f.rn f.rm f.rt.toFin
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind f.optionBits) (f.scaleBit == 1#1) := by
    unfold registerProg
    rw [size, valid]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

theorem stepStrVReg (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpRegister.Str.Fields)
    (cf : classifyForm w = some SimdFpRegister.Str.form)
    (enc : SimdFpRegister.Str.encode f = w)
    (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : SimdFpRegister.optionInvalid f.optionBits = false)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (grant : WriteGrant E s₀ (address x f.rn + strIndex x f sz) sz.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (strVRegResult x f sz)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpRegister.Str.data rfl
    cf f enc _ _ _ (strRegShape f sz size valid) rfl ?_
  intro s a u site
  unfold registerVectorProg
  rw [run_peek]
  obtain ⟨z, run, er, em⟩ := IsaWitness.Release.Export.KitLoad.bumps_run IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites u
  rw [run]
  have index : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 f.rm u.regs =
      KitL1.rd64G f.rm x.core.g := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [site.gpr]
    rfl
  rw [index]
  have next : TransferSite s₀ x s a z pc w SimdFpRegister.Str.form.seeIndex :=
    ⟨site.pre, site.ready, site.sep, site.exec, er.trans site.regs, em.trans site.mem,
      site.enabled.of_regs er, by rw [er]; exact site.idle, by rw [er]; exact site.gpr,
      by rw [er]; exact site.sp, by unfold bank; rw [er]; exact site.vec⟩
  exact runStore next sz f.rn f.rt (fun b => b + strIndex x f sz) .offset 0#64 4578 4579 stack grant

end CertiFFI.Card.Walk.Simd
end
