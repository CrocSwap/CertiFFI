/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.VectorStore
public import CertiFFI.Card.Walk.VectorLoad

/-! The plain loads and stores of one vector register (B, H, S, D, Q): at a fixed offset (LDR, STR), unscaled
(LDUR, STUR), and with the base register changed before the access (LDR, STR with `!`). One theorem for the load body and one for the store body. -/
open IsaWitness.Release.Export.SvebM1b (run_peek)
open IsaWitness.Std.Simd (KeepsControls readElement singlePrefixRun writeMem writeThen)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorImmediateMode VectorPairAddressing
  signedVectorProg vectorImmediatePrefix loadVectorThen storeVectorThen vectorPairExit ldrVectorUProg strVectorUProg)
open CertiFFI.Card.Walk.Region (Env)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {s₀ s a u : State} {x : Snap} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {see : Int} {E : Env}

/-- Load, then change the base register if `mode` says so. The access address is `addr base`. -/
theorem TransferSite.load (site : TransferSite s₀ x s a u pc w see) (sz : VectorTransferSize) (rn rt : BitVec 5)
    (addr : BitVec 64 → BitVec 64) (mode : VectorPairAddressing) (off : BitVec 64) (i j : Nat) (tc : Bool)
    (stack : OpStep.stackOK x.core.sp rn) (d : BitVec (sz.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (addr (address x rn)) sz.bytes d) :
    ∃ b, (vectorImmediatePrefix i j .MemOp_LOAD rn tc fun acc base =>
        loadVectorThen sz rt.toFin (addr base) acc (vectorPairExit mode rn (base + off))).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (withBase (withLoad x rt d) mode.writeback rn (address x rn + off))) a b := by
  let k := fun acc base => loadVectorThen sz rt.toFin (addr base) acc (vectorPairExit mode rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := singlePrefixRun i j .MemOp_LOAD rn tc k u site.enabled (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (elementWidth sz) grant) (st := st) (er.trans site.regs) (em.trans site.mem) tc D
  have start := site.start.same (post.1.trans er)
  obtain ⟨b, he, mb, out⟩ := (start.load rt d).exit mode rn (address x rn + off)
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd (withBase_view (withLoad x rt d) _ _ _))⟩
  change (vectorImmediatePrefix _ _ .MemOp_LOAD rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal rn st.regs = address x rn := by rw [er]; exact site.base rn
  rw [base]
  unfold k loadVectorThen
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

theorem TransferSite.save (site : TransferSite s₀ x s a u pc w see) (sz : VectorTransferSize) (rn rt : BitVec 5)
    (addr : BitVec 64 → BitVec 64) (mode : VectorPairAddressing) (off : BitVec 64) (i j : Nat) (tc : Bool)
    (stack : OpStep.stackOK x.core.sp rn) (grant : WriteGrant E s₀ (addr (address x rn)) sz.bytes) :
    ∃ b, (vectorImmediatePrefix i j .MemOp_STORE rn tc fun acc base =>
        storeVectorThen sz rt.toFin (addr base) acc (vectorPairExit mode rn (base + off))).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b
        (withBase (withStore x sz rt (addr (address x rn))) mode.writeback rn (address x rn + off))) a b := by
  let k := fun acc base => storeVectorThen sz rt.toFin (addr base) acc (vectorPairExit mode rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := singlePrefixRun i j .MemOp_STORE rn tc k u site.enabled (site.spOk stack)
  obtain ⟨t, ht, regs, view⟩ := site.singleStore (elementWidth sz) grant er em tc D (storeValue x sz rt)
  let y := withStore x sz rt (addr (address x rn))
  have next : TransferRegs a t y := ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle, regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := next.exit mode rn (address x rn + off)
  refine ⟨b, ?_, out.mid (view.finish mb (withBase_view y _ _ _))⟩
  change (vectorImmediatePrefix i j .MemOp_STORE rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal rn st.regs = address x rn := by rw [er]; exact site.base rn
  rw [base]
  unfold k storeVectorThen
  rw [run_peek, (site.start.same er).source sz rt, run_call _ _ _ () t ht]
  exact he

/-- Both cases of a form (with and without the branch target check) have the body `p`. -/
theorem twoCases {F : Type} (e : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int) (x : F) {p : Prog} (hp : e.prog x = p) :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases e see [], BtiShape see [] p (c.prog Rat x) := by
  subst hp
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

/-! ## LDR and STR at a fixed offset -/
/-- `d` is loaded from the address in x`rn` (or SP) plus the offset. Upper bits of the register become 0. -/
theorem stepLdrVU (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpUnsigned.Ldr.Fields) (cf : classifyForm w = some SimdFpUnsigned.Ldr.form)
    (enc : SimdFpUnsigned.Ldr.encode f = w) (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn + SimdFpUnsigned.offset sz f.imm) sz.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rt d)) := by
  have hp : SimdFpUnsigned.Ldr.program f = ldrVectorUProg sz f.rn f.rt.toFin (SimdFpUnsigned.offset sz f.imm) := by
    unfold SimdFpUnsigned.Ldr.program
    rw [size]
    rfl
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpUnsigned.Ldr.data rfl cf f enc _ _ _
    (twoCases SimdFpUnsigned.Ldr.exec SimdFpUnsigned.Ldr.form.seeIndex f hp) rfl ?_
  intro s a u site
  exact site.load sz f.rn f.rt (fun b => b + SimdFpUnsigned.offset sz f.imm) .offset 0#64 4460 4461 _ stack d grant

theorem stepStrVU (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpUnsigned.Str.Fields) (cf : classifyForm w = some SimdFpUnsigned.Str.form)
    (enc : SimdFpUnsigned.Str.encode f = w) (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (grant : WriteGrant E s₀ (address x f.rn + SimdFpUnsigned.offset sz f.imm) sz.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withStore x sz f.rt (address x f.rn + SimdFpUnsigned.offset sz f.imm))) := by
  have hp : SimdFpUnsigned.Str.program f = strVectorUProg sz f.rn f.rt.toFin (SimdFpUnsigned.offset sz f.imm) := by
    unfold SimdFpUnsigned.Str.program
    rw [size]
    rfl
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpUnsigned.Str.data rfl cf f enc _ _ _
    (twoCases SimdFpUnsigned.Str.exec SimdFpUnsigned.Str.form.seeIndex f hp) rfl ?_
  intro s a u site
  exact site.save sz f.rn f.rt (fun b => b + SimdFpUnsigned.offset sz f.imm) .offset 0#64 4460 4461 _ stack grant

/-! ## LDUR, STUR, and the base register changed first -/
theorem stepLdurV (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpImmediate.Ldur.Fields) (cf : classifyForm w = some SimdFpImmediate.Ldur.form)
    (enc : SimdFpImmediate.Ldur.encode f = w) (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn + sign_extend f.imm 64) sz.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rt d)) := by
  have hp : SimdFpImmediate.Ldur.program f = signedVectorProg .unscaled sz true f.rn f.rt.toFin (sign_extend f.imm 64) := by
    unfold SimdFpImmediate.Ldur.program SimdFpImmediate.immediateProg
    rw [size]
    rfl
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpImmediate.Ldur.data rfl cf f enc _ _ _
    (twoCases SimdFpImmediate.Ldur.exec SimdFpImmediate.Ldur.form.seeIndex f hp) rfl ?_
  intro s a u site
  exact site.load sz f.rn f.rt (fun b => b + sign_extend f.imm 64) .offset (sign_extend f.imm 64) 4612 4613 _ stack d grant

theorem stepSturV (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpImmediate.Stur.Fields) (cf : classifyForm w = some SimdFpImmediate.Stur.form)
    (enc : SimdFpImmediate.Stur.encode f = w) (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (grant : WriteGrant E s₀ (address x f.rn + sign_extend f.imm 64) sz.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withStore x sz f.rt (address x f.rn + sign_extend f.imm 64))) := by
  have hp : SimdFpImmediate.Stur.program f = signedVectorProg .unscaled sz false f.rn f.rt.toFin (sign_extend f.imm 64) := by
    unfold SimdFpImmediate.Stur.program SimdFpImmediate.immediateProg
    rw [size]
    rfl
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpImmediate.Stur.data rfl cf f enc _ _ _
    (twoCases SimdFpImmediate.Stur.exec SimdFpImmediate.Stur.form.seeIndex f hp) rfl ?_
  intro s a u site
  exact site.save sz f.rn f.rt (fun b => b + sign_extend f.imm 64) .offset (sign_extend f.imm 64) 4612 4613 _ stack grant

end CertiFFI.Card.Walk.Simd
end
