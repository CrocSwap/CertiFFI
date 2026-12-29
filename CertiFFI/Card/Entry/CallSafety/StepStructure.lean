/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdSteps
public import CertiFFI.Card.Entry.CallSafety.StructureLoads
public import CertiFFI.Card.Entry.CallSafety.StructureStores
public import CertiFFI.Card.Entry.CallSafety.Layout
import OSWitness.Standard.V1CallLinuxDefs
public import IsaWitness.Release.Export.TwoRunStructure

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Release.Export.TwoRunStepParts.Structure
open IsaWitness.Release.Export.SvebM1b (run_call run_peek)
open IsaWitness.Std.Simd (KeepsControls readElement writeMem writeThen enabled_iff_access)
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable {s₀ s a u : State} {x : Snap} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {see : Int} {E : Env}

theorem laneWidth (lane : StructureLaneSize) : Table.Width lane.bytes := by
  unfold Table.Width
  cases lane <;> decide +kernel

/-- LD1R is selected by scale 3 of Ld1Lane in classifyForm. -/
theorem stepLd1R (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld1Lane.Fields)
    (cf : classifyForm w = some Ld1Lane.form) (enc : Ld1Lane.encode f = w)
    (sz : StructureSize) (valid : Ld1Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (sz.lane.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn) sz.lane.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rt (repeatedLane sz d))) := by
  have shape : ∀ c ∈ Ld1Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld1Lane.form.seeIndex [7,4338]
      (singleStructureProg true (.replicate sz) f.rn none (target f.rt)) (c.prog Rat f) := by
    rw [← ld1Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld1Lane.data rfl cf f enc _ _ _ shape rfl ?_
  intro s a u site
  let k := fun acc base => replicateProg sz (target f.rt) base acc speSIMDFPTail
  let tc := structureTag f.rn none
  obtain ⟨st, D, er, em, run⟩ := structurePrefix 4335 4336 4337 true f.rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (laneWidth sz.lane) grant) (st := st) (er.trans site.regs) (em.trans site.mem) tc D
  have start := site.start.same (post.1.trans er)
  obtain ⟨b, he, mb, out⟩ := (start.load f.rt (repeatedLane sz d)).exit .offset f.rn 0
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd rfl)⟩
  change (structureBaseProg [4335,4336,4337] true f.rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k replicateProg
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

/-- The index register is read before the update, including when rm = rn. -/
def afterIndex (x : Snap) (rn rm : BitVec 5) (stride : BitVec 64) : BitVec 64 :=
  address x rn + if rm.toNat = 31 then stride else x.core.g[rm.toNat]?.getD 0

theorem TransferRegs.finishStructure (h : TransferRegs a u x)
    (rn rm : BitVec 5) (stride : BitVec 64) :
    ∃ b, (structureExitProg rn (some rm) (address x rn) stride).run u = .ok () b ∧ b.mem = u.mem ∧
      TransferRegs a b (withBase x true rn (afterIndex x rn rm stride)) := by
  have tail : speSIMDFPTail.run u = .ok () u := by
    unfold speSIMDFPTail
    rw [IsaWitness.Release.Export.SvebM1b.run_test]
    simp only [h.idle, Bool.false_eq_true, ite_false]
    rfl
  simp only [structureExitProg, IsaWitness.Release.Export.TwoRunSimdSteps.sequence_run,
    Bind.bind, EStateM.bind, tail]
  let v := afterIndex x rn rm stride
  have post : (postProg rn rm (address x rn) stride).run u = (writeBaseProg rn v).run u := by
    unfold postProg
    by_cases m : rm.toNat = 31
    · simp only [m, ite_true, v, afterIndex]
    · rw [ite_eq_right m, run_peek]
      simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, m, ite_false, h.gpr, v, afterIndex]
  rw [post]
  unfold writeBaseProg
  split <;> rename_i hn
  · refine ⟨_, rfl, rfl, h.base true rn v ?_⟩
    simp only [IsaWitness.Std.Simd.writeBase, hn, ite_true]
  · refine ⟨_, rfl, rfl, h.base true rn v ?_⟩
    simp only [IsaWitness.Std.Simd.writeBase, hn, ite_true, ite_false]

theorem TransferRegs.fullSource (h : TransferRegs a u x) (rt : BitVec 5) :
    IsaWitness.Forms.Impl.SimdReg.readV (target rt) 128 u.regs = IsaWitness.Std.Simd.read x.v rt := by
  rw [← h.vec]
  rfl

def withLaneStore (x : Snap) (rn rt : BitVec 5) (l : StructureLaneSize) (e : Nat) : Snap :=
  { x with core.V := storeBytes x.core.V (address x rn) l.bytes (structureElemRead ⟨true,l⟩ e (IsaWitness.Std.Simd.read x.v rt)) }

theorem stepLd1Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld1Lane.Fields)
    (cf : classifyForm w = some Ld1Lane.form) (enc : Ld1Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld1Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (l.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn) l.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d))) := by
  have shape : ∀ c ∈ Ld1Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld1Lane.form.seeIndex [7,4338]
      (singleStructureProg true (.lane l e) f.rn none (target f.rt)) (c.prog Rat f) := by
    rw [← ld1Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld1Lane.data rfl cf f enc _ _ _ shape rfl ?_
  intro s a u site
  let k := fun acc (base : BitVec 64) => loadStructureLane ⟨true,l⟩ e.val (target f.rt) base acc
    speSIMDFPTail
  let tc := structureTag f.rn none
  obtain ⟨st, D, er, em, run⟩ := structurePrefix 4335 4336 4337 true f.rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (laneWidth l) grant) (st := st) (er.trans site.regs) (em.trans site.mem) tc D
  have start := site.start.same (post.1.trans er)
  have next := start.load f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d)
  obtain ⟨b, he, mb, out⟩ := next.exit .offset f.rn 0
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd rfl)⟩
  change (structureBaseProg [4335,4336,4337] true f.rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k loadStructureLane
  rw [run_peek]
  erw [(site.start.same er).fullSource f.rt]
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

theorem stepLd1LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld1LanePost.Fields)
    (cf : classifyForm w = some Ld1LanePost.form) (enc : Ld1LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld1LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (l.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn) l.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withBase (withLoad x f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d)) true f.rn (afterIndex x f.rn f.rm (BitVec.ofNat 64 l.bytes)))) := by
  have shape : ∀ c ∈ Ld1LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld1LanePost.form.seeIndex [4339]
      (singleStructureNProg 1 true (.lane l e) f.rn (some f.rm) (target f.rt)) (c.prog Rat f) := by
    rw [← ld1LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld1LanePost.data rfl cf f enc _ _ _ shape (withBase_flags (withLoad x f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d)) _ _ _) ?_
  intro s a u site
  let k := fun acc (base : BitVec 64) => loadStructureLane ⟨true,l⟩ e.val (target f.rt) (base + 0#64) acc
    (structureExitProg f.rn (some f.rm) base (Sail.BitVec.addInt 0#64 (Int.ofNat l.bytes)))
  let tc := structureTag f.rn (some f.rm)
  obtain ⟨st, D, er, em, run⟩ := structurePrefix 4335 4336 4337 true f.rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (laneWidth l) grant) (st := st) (er.trans site.regs) (em.trans site.mem) tc D
  have start := site.start.same (post.1.trans er)
  have next := start.load f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d)
  obtain ⟨b, he, mb, out⟩ := next.finishStructure f.rn f.rm (BitVec.ofNat 64 l.bytes)
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd (withBase_view (withLoad x f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d)) _ _ _))⟩
  change (structureBaseProg [4335,4336,4337] true f.rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k loadStructureLane
  rw [BitVec.add_zero, strideEq]
  rw [run_peek]
  erw [(site.start.same er).fullSource f.rt]
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

theorem stepSt1Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St1Lane.Fields)
    (cf : classifyForm w = some St1Lane.form) (enc : St1Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St1Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn) (grant : WriteGrant E s₀ (address x f.rn) l.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLaneStore x f.rn f.rt l e.val)) := by
  have shape : ∀ c ∈ St1Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St1Lane.form.seeIndex [7,4354]
      (singleStructureNProg 1 false (.lane l e) f.rn none (target f.rt)) (c.prog Rat f) := by
    rw [← st1Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St1Lane.data rfl cf f enc _ _ _ shape rfl ?_
  intro s a u site
  let k := fun acc (base : BitVec 64) => storeStructureLane ⟨true,l⟩ e.val (target f.rt) (base + 0#64) acc
    speSIMDFPTail
  let tc := structureTag f.rn none
  obtain ⟨st, D, er, em, run⟩ := structurePrefix 4335 4336 4337 false f.rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  obtain ⟨t, ht, regs, view⟩ := site.singleStore (laneWidth l) grant er em tc D
    (structureElemRead ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt))
  have next : TransferRegs a t (withLaneStore x f.rn f.rt l e.val) :=
    ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle, regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := next.exit .offset f.rn 0
  refine ⟨b, ?_, out.mid (view.finish mb rfl)⟩
  change (structureBaseProg [4335,4336,4337] false f.rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k storeStructureLane
  rw [BitVec.add_zero]
  rw [run_peek]
  erw [(site.start.same er).fullSource f.rt]
  rw [run_call _ _ _ () t ht]
  exact he

theorem stepSt1LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St1LanePost.Fields)
    (cf : classifyForm w = some St1LanePost.form) (enc : St1LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St1LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn) (grant : WriteGrant E s₀ (address x f.rn) l.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withBase (withLaneStore x f.rn f.rt l e.val) true f.rn (afterIndex x f.rn f.rm (BitVec.ofNat 64 l.bytes)))) := by
  have shape : ∀ c ∈ St1LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St1LanePost.form.seeIndex [4355]
      (singleStructureProg false (.lane l e) f.rn (some f.rm) (target f.rt)) (c.prog Rat f) := by
    rw [← st1LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St1LanePost.data rfl cf f enc _ _ _ shape (withBase_flags (withLaneStore x f.rn f.rt l e.val) _ _ _) ?_
  intro s a u site
  let k := fun acc (base : BitVec 64) => storeStructureLane ⟨true,l⟩ e.val (target f.rt) base acc
    (structureExitProg f.rn (some f.rm) base (BitVec.ofNat 64 l.bytes))
  let tc := structureTag f.rn (some f.rm)
  obtain ⟨st, D, er, em, run⟩ := structurePrefix 4335 4336 4337 false f.rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  obtain ⟨t, ht, regs, view⟩ := site.singleStore (laneWidth l) grant er em tc D
    (structureElemRead ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt))
  have next : TransferRegs a t (withLaneStore x f.rn f.rt l e.val) :=
    ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle, regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := next.finishStructure f.rn f.rm (BitVec.ofNat 64 l.bytes)
  refine ⟨b, ?_, out.mid (view.finish mb (withBase_view (withLaneStore x f.rn f.rt l e.val) _ _ _))⟩
  change (structureBaseProg [4335,4336,4337] false f.rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k storeStructureLane
  rw [run_peek]
  erw [(site.start.same er).fullSource f.rt]
  rw [run_call _ _ _ () t ht]
  exact he

theorem stepLd1RPost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld1LanePost.Fields)
    (cf : classifyForm w = some Ld1LanePost.form) (enc : Ld1LanePost.encode f = w)
    (sz : StructureSize) (valid : Ld1LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (sz.lane.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn) sz.lane.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withBase (withLoad x f.rt (repeatedLaneN sz d)) true f.rn (afterIndex x f.rn f.rm (BitVec.ofNat 64 sz.lane.bytes)))) := by
  have shape : ∀ c ∈ Ld1LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld1LanePost.form.seeIndex [4339]
      (singleStructureNProg 1 true (.replicate sz) f.rn (some f.rm) (target f.rt)) (c.prog Rat f) := by
    rw [← ld1LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld1LanePost.data rfl cf f enc _ _ _ shape (withBase_flags (withLoad x f.rt (repeatedLaneN sz d)) _ _ _) ?_
  intro s a u site
  let k := fun acc (base : BitVec 64) => replicateProgN sz (target f.rt) (base + 0#64) acc
    (structureExitProg f.rn (some f.rm) base (Sail.BitVec.addInt 0#64 (Int.ofNat sz.lane.bytes)))
  let tc := structureTag f.rn (some f.rm)
  obtain ⟨st, D, er, em, run⟩ := structurePrefix 4335 4336 4337 true f.rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (laneWidth sz.lane) grant) (st := st) (er.trans site.regs) (em.trans site.mem) tc D
  have start := site.start.same (post.1.trans er)
  have next := start.load f.rt (repeatedLaneN sz d)
  obtain ⟨b, he, mb, out⟩ := next.finishStructure f.rn f.rm (BitVec.ofNat 64 sz.lane.bytes)
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd (withBase_view (withLoad x f.rt (repeatedLaneN sz d)) _ _ _))⟩
  change (structureBaseProg [4335,4336,4337] true f.rn tc k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k replicateProgN
  rw [BitVec.add_zero, strideEq]
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

def updateIndex (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (stride : BitVec 64) : Snap :=
  match post with
  | none => x
  | some rm => withBase x true rn (afterIndex x rn rm stride)

theorem indexFlags (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (stride : BitVec 64) :
    (updateIndex x rn post stride).core.fl = x.core.fl := by
  cases post with
  | none => rfl
  | some rm => exact withBase_flags x true rn _

theorem indexView (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (stride : BitVec 64) :
    (updateIndex x rn post stride).core.V = x.core.V := by
  cases post with
  | none => rfl
  | some rm => exact withBase_view x true rn _

theorem TransferRegs.endParts (h : TransferRegs a u x)
    (rn : BitVec 5) (post : Option (BitVec 5)) (stride : BitVec 64) :
    ∃ b, (structureExitProg rn post (address x rn) stride).run u = .ok () b ∧ b.mem = u.mem ∧
      TransferRegs a b (updateIndex x rn post stride) := by
  cases post with
  | none => exact h.exit .offset rn 0
  | some rm => exact h.finishStructure rn rm stride

def saved (x : Snap) (rn : BitVec 5) (sz : StructureSize) (ps : List Part) : Snap :=
  { x with core.V := saveParts x.v sz (address x rn) ps 0 x.core.V }

def storeResult (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize)
    (ps : List Part) : Snap :=
  updateIndex (saved x rn sz ps) rn post (skipParts sz ps.length 0)

theorem TransferSite.storeParts (site : TransferSite s₀ x s a u pc w see)
    (i j l : Nat) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (ps : List Part)
    (stack : OpStep.stackOK x.core.sp rn)
    (perm : grantsFor (WriteGrant E s₀) (address x rn) sz ps.length 0) :
    ∃ b, (body i j l sz false rn post ps).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (storeResult x rn post sz ps)) a b := by
  let tc := structureTag rn post
  let k := fun acc base => transfers sz false base acc ps 0 (structureExitProg rn post base)
  obtain ⟨st, D, er, em, run⟩ := structurePrefix i j l false rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  have initial := site.beginStores (E := E) er em tc D
  obtain ⟨t, loop, last⟩ := initial.many sz (address x rn) ps 0 perm (structureExitProg rn post (address x rn))
  have regs := last.regs
  have finalRegs : TransferRegs a t (saved x rn sz ps) :=
    ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle, regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := finalRegs.endParts rn post (skipParts sz ps.length 0)
  refine ⟨b, ?_, out.mid (last.view.finish mb (indexView (saved x rn sz ps) rn post _))⟩
  change (structureBaseProg [i,j,l] false rn tc k).run u = _
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal rn st.regs = address x rn := by
    rw [er]; exact site.base rn
  rw [run, base]
  exact loop.trans he

theorem stepSt1 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St1.Fields)
    (cf : classifyForm w = some St1.form) (enc : St1.encode f = w)
    (fmt : StructureShape) (valid : St1.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St1.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St1.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← st1_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St1.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt1MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St1MultiplePost.Fields)
    (cf : classifyForm w = some St1MultiplePost.form) (enc : St1MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : St1MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St1MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St1MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleStorePost_body, ← st1MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St1MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt2 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St2.Fields)
    (cf : classifyForm w = some St2.form) (enc : St2.encode f = w)
    (fmt : StructureShape) (valid : St2.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St2.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St2.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← st2_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St2.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt2Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St2Lane.Fields)
    (cf : classifyForm w = some St2Lane.form) (enc : St2Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St2Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)))) := by
  have shape : ∀ c ∈ St2Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St2Lane.form.seeIndex [7, 4356]
      (body 4335 4336 4337 ⟨true,l⟩ false f.rn none (columns 2 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← st2Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St2Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn ⟨true,l⟩ (columns 2 (target f.rt) (some e.val))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4335 4336 4337 f.rn none ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) stack perm

theorem stepSt2LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St2LanePost.Fields)
    (cf : classifyForm w = some St2LanePost.form) (enc : St2LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St2LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)))) := by
  have shape : ∀ c ∈ St2LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St2LanePost.form.seeIndex [4357]
      (body 4335 4336 4337 ⟨true,l⟩ false f.rn (some f.rm) (columns 2 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← st2LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St2LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn ⟨true,l⟩ (columns 2 (target f.rt) (some e.val))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4335 4336 4337 f.rn (some f.rm) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) stack perm

theorem stepSt2MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St2MultiplePost.Fields)
    (cf : classifyForm w = some St2MultiplePost.form) (enc : St2MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : St2MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St2MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St2MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleStorePost_body, ← st2MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St2MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt3 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St3.Fields)
    (cf : classifyForm w = some St3.form) (enc : St3.encode f = w)
    (fmt : StructureShape) (valid : St3.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St3.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St3.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← st3_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St3.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt3Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St3Lane.Fields)
    (cf : classifyForm w = some St3Lane.form) (enc : St3Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St3Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)))) := by
  have shape : ∀ c ∈ St3Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St3Lane.form.seeIndex [7, 4358]
      (body 4335 4336 4337 ⟨true,l⟩ false f.rn none (columns 3 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← st3Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St3Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn ⟨true,l⟩ (columns 3 (target f.rt) (some e.val))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4335 4336 4337 f.rn none ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) stack perm

theorem stepSt3LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St3LanePost.Fields)
    (cf : classifyForm w = some St3LanePost.form) (enc : St3LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St3LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)))) := by
  have shape : ∀ c ∈ St3LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St3LanePost.form.seeIndex [4359]
      (body 4335 4336 4337 ⟨true,l⟩ false f.rn (some f.rm) (columns 3 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← st3LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St3LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn ⟨true,l⟩ (columns 3 (target f.rt) (some e.val))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4335 4336 4337 f.rn (some f.rm) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) stack perm

theorem stepSt3MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St3MultiplePost.Fields)
    (cf : classifyForm w = some St3MultiplePost.form) (enc : St3MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : St3MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St3MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St3MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleStorePost_body, ← st3MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St3MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt4 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St4.Fields)
    (cf : classifyForm w = some St4.form) (enc : St4.encode f = w)
    (fmt : StructureShape) (valid : St4.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St4.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St4.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← st4_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St4.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

theorem stepSt4Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St4Lane.Fields)
    (cf : classifyForm w = some St4Lane.form) (enc : St4Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St4Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn none ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)))) := by
  have shape : ∀ c ∈ St4Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St4Lane.form.seeIndex [7, 4360]
      (body 4335 4336 4337 ⟨true,l⟩ false f.rn none (columns 4 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← st4Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St4Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn ⟨true,l⟩ (columns 4 (target f.rt) (some e.val))) f.rn none _) ?_
  intro s a u site
  exact site.storeParts 4335 4336 4337 f.rn none ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) stack perm

theorem stepSt4LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St4LanePost.Fields)
    (cf : classifyForm w = some St4LanePost.form) (enc : St4LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St4LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)))) := by
  have shape : ∀ c ∈ St4LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St4LanePost.form.seeIndex [4361]
      (body 4335 4336 4337 ⟨true,l⟩ false f.rn (some f.rm) (columns 4 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← st4LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St4LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn ⟨true,l⟩ (columns 4 (target f.rt) (some e.val))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4335 4336 4337 f.rn (some f.rm) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) stack perm

theorem stepSt4MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : St4MultiplePost.Fields)
    (cf : classifyForm w = some St4MultiplePost.form) (enc : St4MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : St4MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (perm : grantsFor (WriteGrant E s₀) (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  have shape : ∀ c ∈ St4MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape St4MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) false f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleStorePost_body, ← st4MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr St4MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (saved x f.rn (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt))) f.rn (some f.rm) _) ?_
  intro s a u site
  exact site.storeParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack perm

def loadResult (x : Snap) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize)
    (ps : List Part) (d : Nat → BitVec (sz.lane.bytes * 8)) : Snap :=
  updateIndex (loadedParts x sz ps d) rn post (skipParts sz ps.length 0)

theorem TransferSite.loadParts (site : TransferSite s₀ x s a u pc w see)
    (i j l : Nat) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (ps : List Part)
    (stack : OpStep.stackOK x.core.sp rn) (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x rn) sz ps.length 0 d) :
    ∃ b, (body i j l sz true rn post ps).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (loadResult x rn post sz ps d)) a b := by
  let tc := structureTag rn post
  let k := fun acc base => transfers sz true base acc ps 0 (structureExitProg rn post base)
  obtain ⟨st, D, er, em, run⟩ := structurePrefix i j l true rn tc k u
    ((enabled_iff_access u).mp site.enabled) (site.spOk stack)
  have initial := site.beginReads er em tc D
  obtain ⟨t, loop, last⟩ := initial.many sz (address x rn) ps 0 d perm (structureExitProg rn post (address x rn))
  obtain ⟨b, he, mb, out⟩ := last.regs.endParts rn post (skipParts sz ps.length 0)
  refine ⟨b, ?_, out.mid (site.readFrame mb last.cfg (fun q _ => last.view q) ?_)⟩
  · change (structureBaseProg [i,j,l] true rn tc k).run u = _
    have base : IsaWitness.Release.Export.KitLdpPost.baseVal rn st.regs = address x rn := by
      rw [er]; exact site.base rn
    rw [run, base]
    have eq : address (loadedParts x sz ps d) rn = address x rn := by
      unfold address
      rw [loadedParts_core]
    rw [eq] at he
    exact loop.trans he
  · rw [indexView, loadedParts_core]

theorem stepLd1 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld1.Fields)
    (cf : classifyForm w = some Ld1.form) (enc : Ld1.encode f = w)
    (fmt : StructureShape) (valid : Ld1.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld1.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld1.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← ld1_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld1.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd1MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld1MultiplePost.Fields)
    (cf : classifyForm w = some Ld1MultiplePost.form) (enc : Ld1MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : Ld1MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld1MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld1MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleLoadPost_body, ← ld1MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld1MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd2 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld2.Fields)
    (cf : classifyForm w = some Ld2.form) (enc : Ld2.encode f = w)
    (fmt : StructureShape) (valid : Ld2.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld2.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld2.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← ld2_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld2.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd2Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld2Lane.Fields)
    (cf : classifyForm w = some Ld2Lane.form) (enc : Ld2Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld2Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (l.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) d)) := by
  have shape : ∀ c ∈ Ld2Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld2Lane.form.seeIndex [7, 4342]
      (body 4335 4336 4337 ⟨true,l⟩ true f.rn none (columns 2 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← ld2Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld2Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn none ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) stack d perm

theorem stepLd2R (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld2Lane.Fields)
    (cf : classifyForm w = some Ld2Lane.form) (enc : Ld2Lane.encode f = w)
    (sz : StructureSize) (valid : Ld2Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) sz (columns 2 (target f.rt) none).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none sz (columns 2 (target f.rt) none) d)) := by
  have shape : ∀ c ∈ Ld2Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld2Lane.form.seeIndex [7, 4342]
      (body 4335 4336 4337 sz true f.rn none (columns 2 (target f.rt) none)) (c.prog Rat f) := by
    rw [← replicate_body, ← ld2Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld2Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x sz (columns 2 (target f.rt) none) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn none sz (columns 2 (target f.rt) none) stack d perm

theorem stepLd2LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld2LanePost.Fields)
    (cf : classifyForm w = some Ld2LanePost.form) (enc : Ld2LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld2LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (l.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) d)) := by
  have shape : ∀ c ∈ Ld2LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld2LanePost.form.seeIndex [4343]
      (body 4335 4336 4337 ⟨true,l⟩ true f.rn (some f.rm) (columns 2 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← ld2LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld2LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn (some f.rm) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) stack d perm

theorem stepLd2RPost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld2LanePost.Fields)
    (cf : classifyForm w = some Ld2LanePost.form) (enc : Ld2LanePost.encode f = w)
    (sz : StructureSize) (valid : Ld2LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) sz (columns 2 (target f.rt) none).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) sz (columns 2 (target f.rt) none) d)) := by
  have shape : ∀ c ∈ Ld2LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld2LanePost.form.seeIndex [4343]
      (body 4335 4336 4337 sz true f.rn (some f.rm) (columns 2 (target f.rt) none)) (c.prog Rat f) := by
    rw [← replicate_body, ← ld2LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld2LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x sz (columns 2 (target f.rt) none) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn (some f.rm) sz (columns 2 (target f.rt) none) stack d perm

theorem stepLd2MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld2MultiplePost.Fields)
    (cf : classifyForm w = some Ld2MultiplePost.form) (enc : Ld2MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : Ld2MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld2MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld2MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleLoadPost_body, ← ld2MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld2MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd3 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld3.Fields)
    (cf : classifyForm w = some Ld3.form) (enc : Ld3.encode f = w)
    (fmt : StructureShape) (valid : Ld3.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld3.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld3.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← ld3_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld3.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd3Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld3Lane.Fields)
    (cf : classifyForm w = some Ld3Lane.form) (enc : Ld3Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld3Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (l.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) d)) := by
  have shape : ∀ c ∈ Ld3Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld3Lane.form.seeIndex [7, 4346]
      (body 4335 4336 4337 ⟨true,l⟩ true f.rn none (columns 3 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← ld3Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld3Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn none ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) stack d perm

theorem stepLd3R (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld3Lane.Fields)
    (cf : classifyForm w = some Ld3Lane.form) (enc : Ld3Lane.encode f = w)
    (sz : StructureSize) (valid : Ld3Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) sz (columns 3 (target f.rt) none).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none sz (columns 3 (target f.rt) none) d)) := by
  have shape : ∀ c ∈ Ld3Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld3Lane.form.seeIndex [7, 4346]
      (body 4335 4336 4337 sz true f.rn none (columns 3 (target f.rt) none)) (c.prog Rat f) := by
    rw [← replicate_body, ← ld3Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld3Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x sz (columns 3 (target f.rt) none) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn none sz (columns 3 (target f.rt) none) stack d perm

theorem stepLd3LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld3LanePost.Fields)
    (cf : classifyForm w = some Ld3LanePost.form) (enc : Ld3LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld3LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (l.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) d)) := by
  have shape : ∀ c ∈ Ld3LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld3LanePost.form.seeIndex [4347]
      (body 4335 4336 4337 ⟨true,l⟩ true f.rn (some f.rm) (columns 3 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← ld3LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld3LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn (some f.rm) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) stack d perm

theorem stepLd3RPost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld3LanePost.Fields)
    (cf : classifyForm w = some Ld3LanePost.form) (enc : Ld3LanePost.encode f = w)
    (sz : StructureSize) (valid : Ld3LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) sz (columns 3 (target f.rt) none).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) sz (columns 3 (target f.rt) none) d)) := by
  have shape : ∀ c ∈ Ld3LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld3LanePost.form.seeIndex [4347]
      (body 4335 4336 4337 sz true f.rn (some f.rm) (columns 3 (target f.rt) none)) (c.prog Rat f) := by
    rw [← replicate_body, ← ld3LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld3LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x sz (columns 3 (target f.rt) none) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn (some f.rm) sz (columns 3 (target f.rt) none) stack d perm

theorem stepLd3MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld3MultiplePost.Fields)
    (cf : classifyForm w = some Ld3MultiplePost.form) (enc : Ld3MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : Ld3MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld3MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld3MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleLoadPost_body, ← ld3MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld3MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd4 (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld4.Fields)
    (cf : classifyForm w = some Ld4.form) (enc : Ld4.encode f = w)
    (fmt : StructureShape) (valid : Ld4.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld4.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld4.form.seeIndex [7]
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn none (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multiple_body, ← ld4_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld4.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm

theorem stepLd4Lane (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld4Lane.Fields)
    (cf : classifyForm w = some Ld4Lane.form) (enc : Ld4Lane.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld4Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (l.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) d)) := by
  have shape : ∀ c ∈ Ld4Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld4Lane.form.seeIndex [7, 4350]
      (body 4335 4336 4337 ⟨true,l⟩ true f.rn none (columns 4 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← ld4Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld4Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn none ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) stack d perm

theorem stepLd4R (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld4Lane.Fields)
    (cf : classifyForm w = some Ld4Lane.form) (enc : Ld4Lane.encode f = w)
    (sz : StructureSize) (valid : Ld4Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) sz (columns 4 (target f.rt) none).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn none sz (columns 4 (target f.rt) none) d)) := by
  have shape : ∀ c ∈ Ld4Lane.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld4Lane.form.seeIndex [7, 4350]
      (body 4335 4336 4337 sz true f.rn none (columns 4 (target f.rt) none)) (c.prog Rat f) := by
    rw [← replicate_body, ← ld4Lane_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld4Lane.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x sz (columns 4 (target f.rt) none) d) f.rn none _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn none sz (columns 4 (target f.rt) none) stack d perm

theorem stepLd4LanePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld4LanePost.Fields)
    (cf : classifyForm w = some Ld4LanePost.form) (enc : Ld4LanePost.encode f = w)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld4LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (l.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) d)) := by
  have shape : ∀ c ∈ Ld4LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld4LanePost.form.seeIndex [4351]
      (body 4335 4336 4337 ⟨true,l⟩ true f.rn (some f.rm) (columns 4 (target f.rt) (some e.val))) (c.prog Rat f) := by
    rw [← lane_body, ← ld4LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld4LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn (some f.rm) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) stack d perm

theorem stepLd4RPost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld4LanePost.Fields)
    (cf : classifyForm w = some Ld4LanePost.form) (enc : Ld4LanePost.encode f = w)
    (sz : StructureSize) (valid : Ld4LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec (sz.lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) sz (columns 4 (target f.rt) none).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) sz (columns 4 (target f.rt) none) d)) := by
  have shape : ∀ c ∈ Ld4LanePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld4LanePost.form.seeIndex [4351]
      (body 4335 4336 4337 sz true f.rn (some f.rm) (columns 4 (target f.rt) none)) (c.prog Rat f) := by
    rw [← replicate_body, ← ld4LanePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld4LanePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x sz (columns 4 (target f.rt) none) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4335 4336 4337 f.rn (some f.rm) sz (columns 4 (target f.rt) none) stack d perm

theorem stepLd4MultiplePost (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (x : Snap) (f : Ld4MultiplePost.Fields)
    (cf : classifyForm w = some Ld4MultiplePost.form) (enc : Ld4MultiplePost.encode f = w)
    (fmt : StructureShape) (valid : Ld4MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (d : Nat → BitVec ((memorySize f.q f.size).lane.bytes * 8))
    (perm : readsFor s₀ x.core.V (address x f.rn) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length 0 d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d)) := by
  have shape : ∀ c ∈ Ld4MultiplePost.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Ld4MultiplePost.form.seeIndex []
      (body 4362 4363 4364 (memorySize f.q f.size) true f.rn (some f.rm) (order (memorySize f.q f.size) fmt (target f.rt))) (c.prog Rat f) := by
    rw [← multipleLoadPost_body, ← ld4MultiplePost_program f valid]
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    cases h
  refine memoryTimed good det mem nextMem hw hnext hc nr Ld4MultiplePost.data rfl cf f enc _ _ _ shape
    (indexFlags (loadedParts x (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) d) f.rn (some f.rm) _ |>.trans (by rw [loadedParts_core])) ?_
  intro s a u site
  exact site.loadParts 4362 4363 4364 f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) stack d perm
end CertiFFI.Card.Walk.Simd
end
