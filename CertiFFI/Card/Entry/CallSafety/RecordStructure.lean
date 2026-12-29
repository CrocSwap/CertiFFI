/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StructureBlock

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MoreSteps
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Forms.Impl.LdstKit IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Release.Export.TwoRunStepParts.Structure
open IsaWitness.Std.Simd (KeepsControls)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

variable {plan : AccessPlan} {E : Env} {pc next : BitVec 64}
  {scope : BitVec 64 → Prop} {s : State} {x : Snap}

theorem ld1 (f : Ld1.Fields)
    (h : Site plan E pc next (.more (.ld1 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld1 f)).encode)
    (fmt : StructureShape) (valid : Ld1.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld1 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd1 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld1Lane (f : Ld1Lane.Fields)
    (h : Site plan E pc next (.more (.ld1Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld1Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld1Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) l.bytes 1)
    (d : BitVec (l.bytes * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) l.bytes d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (withLoad x f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld1Lane f)) = .memory ⟨f.rn,0,l.bytes,false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,Nat.one_mul] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨rfl,d,rd⟩
  · exact stepLd1Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ rd

theorem ld1LanePost (f : Ld1LanePost.Fields)
    (h : Site plan E pc next (.more (.ld1LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld1LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld1LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) l.bytes 1)
    (d : BitVec (l.bytes * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) l.bytes d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (withBase (withLoad x f.rt (structureElemPut ⟨true,l⟩ e.val (IsaWitness.Std.Simd.read x.v f.rt) d)) true f.rn (afterIndex x f.rn f.rm (BitVec.ofNat 64 l.bytes)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld1LanePost f)) = .memory ⟨f.rn,0,l.bytes,false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,Nat.one_mul] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨withBase_view ..,d,rd⟩
  · exact stepLd1LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ rd

theorem ld1MultiplePost (f : Ld1MultiplePost.Fields)
    (h : Site plan E pc next (.more (.ld1MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld1MultiplePost f)).encode)
    (fmt : StructureShape) (valid : Ld1MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld1MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd1MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld1R (f : Ld1Lane.Fields)
    (h : Site plan E pc next (.more (.ld1R f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld1R f)).encode)
    (sz : StructureSize) (valid : Ld1Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) sz.lane.bytes 1)
    (d : BitVec (sz.lane.bytes * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) sz.lane.bytes d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (withLoad x f.rt (repeatedLane sz d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld1R f)) = .memory ⟨f.rn,0,sz.lane.bytes,false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,Nat.one_mul]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨rfl,d,rd⟩
  · exact stepLd1R h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ rd

theorem ld1RPost (f : Ld1LanePost.Fields)
    (h : Site plan E pc next (.more (.ld1RPost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld1RPost f)).encode)
    (sz : StructureSize) (valid : Ld1LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) sz.lane.bytes 1)
    (d : BitVec (sz.lane.bytes * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) sz.lane.bytes d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (withBase (withLoad x f.rt (repeatedLaneN sz d)) true f.rn (afterIndex x f.rn f.rm (BitVec.ofNat 64 sz.lane.bytes)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld1RPost f)) = .memory ⟨f.rn,0,sz.lane.bytes,false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,Nat.one_mul]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨withBase_view ..,d,rd⟩
  · exact stepLd1RPost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ rd

theorem ld2 (f : Ld2.Fields)
    (h : Site plan E pc next (.more (.ld2 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld2 f)).encode)
    (fmt : StructureShape) (valid : Ld2.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld2 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd2 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld2Lane (f : Ld2Lane.Fields)
    (h : Site plan E pc next (.more (.ld2Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld2Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld2Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes) 1)
    (d : BitVec (((columns 2 (target f.rt) (some e.val)).length * l.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) (chunks ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld2Lane f)) = .memory ⟨f.rn,0,((columns 2 (target f.rt) (some e.val)).length * l.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd2Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ (reads ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length rd)

theorem ld2LanePost (f : Ld2LanePost.Fields)
    (h : Site plan E pc next (.more (.ld2LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld2LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld2LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes) 1)
    (d : BitVec (((columns 2 (target f.rt) (some e.val)).length * l.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)) (chunks ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld2LanePost f)) = .memory ⟨f.rn,0,((columns 2 (target f.rt) (some e.val)).length * l.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd2LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ (reads ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length rd)

theorem ld2MultiplePost (f : Ld2MultiplePost.Fields)
    (h : Site plan E pc next (.more (.ld2MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld2MultiplePost f)).encode)
    (fmt : StructureShape) (valid : Ld2MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld2MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd2MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld2R (f : Ld2Lane.Fields)
    (h : Site plan E pc next (.more (.ld2R f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld2R f)).encode)
    (sz : StructureSize) (valid : Ld2Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 2 (target f.rt) none).length * sz.lane.bytes) 1)
    (d : BitVec (((columns 2 (target f.rt) none).length * sz.lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 2 (target f.rt) none).length * sz.lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none sz (columns 2 (target f.rt) none) (chunks sz (columns 2 (target f.rt) none).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld2R f)) = .memory ⟨f.rn,0,((columns 2 (target f.rt) none).length * sz.lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,columns_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd2R h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ (reads sz (columns 2 (target f.rt) none).length rd)

theorem ld2RPost (f : Ld2LanePost.Fields)
    (h : Site plan E pc next (.more (.ld2RPost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld2RPost f)).encode)
    (sz : StructureSize) (valid : Ld2LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 2 (target f.rt) none).length * sz.lane.bytes) 1)
    (d : BitVec (((columns 2 (target f.rt) none).length * sz.lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 2 (target f.rt) none).length * sz.lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) sz (columns 2 (target f.rt) none) (chunks sz (columns 2 (target f.rt) none).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld2RPost f)) = .memory ⟨f.rn,0,((columns 2 (target f.rt) none).length * sz.lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,columns_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd2RPost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ (reads sz (columns 2 (target f.rt) none).length rd)

theorem ld3 (f : Ld3.Fields)
    (h : Site plan E pc next (.more (.ld3 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld3 f)).encode)
    (fmt : StructureShape) (valid : Ld3.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld3 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd3 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld3Lane (f : Ld3Lane.Fields)
    (h : Site plan E pc next (.more (.ld3Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld3Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld3Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes) 1)
    (d : BitVec (((columns 3 (target f.rt) (some e.val)).length * l.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) (chunks ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld3Lane f)) = .memory ⟨f.rn,0,((columns 3 (target f.rt) (some e.val)).length * l.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd3Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ (reads ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length rd)

theorem ld3LanePost (f : Ld3LanePost.Fields)
    (h : Site plan E pc next (.more (.ld3LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld3LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld3LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes) 1)
    (d : BitVec (((columns 3 (target f.rt) (some e.val)).length * l.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)) (chunks ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld3LanePost f)) = .memory ⟨f.rn,0,((columns 3 (target f.rt) (some e.val)).length * l.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd3LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ (reads ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length rd)

theorem ld3MultiplePost (f : Ld3MultiplePost.Fields)
    (h : Site plan E pc next (.more (.ld3MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld3MultiplePost f)).encode)
    (fmt : StructureShape) (valid : Ld3MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld3MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd3MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld3R (f : Ld3Lane.Fields)
    (h : Site plan E pc next (.more (.ld3R f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld3R f)).encode)
    (sz : StructureSize) (valid : Ld3Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 3 (target f.rt) none).length * sz.lane.bytes) 1)
    (d : BitVec (((columns 3 (target f.rt) none).length * sz.lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 3 (target f.rt) none).length * sz.lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none sz (columns 3 (target f.rt) none) (chunks sz (columns 3 (target f.rt) none).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld3R f)) = .memory ⟨f.rn,0,((columns 3 (target f.rt) none).length * sz.lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,columns_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd3R h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ (reads sz (columns 3 (target f.rt) none).length rd)

theorem ld3RPost (f : Ld3LanePost.Fields)
    (h : Site plan E pc next (.more (.ld3RPost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld3RPost f)).encode)
    (sz : StructureSize) (valid : Ld3LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 3 (target f.rt) none).length * sz.lane.bytes) 1)
    (d : BitVec (((columns 3 (target f.rt) none).length * sz.lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 3 (target f.rt) none).length * sz.lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) sz (columns 3 (target f.rt) none) (chunks sz (columns 3 (target f.rt) none).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld3RPost f)) = .memory ⟨f.rn,0,((columns 3 (target f.rt) none).length * sz.lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,columns_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd3RPost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ (reads sz (columns 3 (target f.rt) none).length rd)

theorem ld4 (f : Ld4.Fields)
    (h : Site plan E pc next (.more (.ld4 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld4 f)).encode)
    (fmt : StructureShape) (valid : Ld4.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld4 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd4 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld4Lane (f : Ld4Lane.Fields)
    (h : Site plan E pc next (.more (.ld4Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld4Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld4Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes) 1)
    (d : BitVec (((columns 4 (target f.rt) (some e.val)).length * l.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) (chunks ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld4Lane f)) = .memory ⟨f.rn,0,((columns 4 (target f.rt) (some e.val)).length * l.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd4Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ (reads ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length rd)

theorem ld4LanePost (f : Ld4LanePost.Fields)
    (h : Site plan E pc next (.more (.ld4LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld4LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : Ld4LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes) 1)
    (d : BitVec (((columns 4 (target f.rt) (some e.val)).length * l.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)) (chunks ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld4LanePost f)) = .memory ⟨f.rn,0,((columns 4 (target f.rt) (some e.val)).length * l.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd4LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack _ (reads ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length rd)

theorem ld4MultiplePost (f : Ld4MultiplePost.Fields)
    (h : Site plan E pc next (.more (.ld4MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld4MultiplePost f)).encode)
    (fmt : StructureShape) (valid : Ld4MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (d : BitVec (((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)) (chunks (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld4MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd4MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack _ (reads (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length rd)

theorem ld4R (f : Ld4Lane.Fields)
    (h : Site plan E pc next (.more (.ld4R f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld4R f)).encode)
    (sz : StructureSize) (valid : Ld4Lane.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 4 (target f.rt) none).length * sz.lane.bytes) 1)
    (d : BitVec (((columns 4 (target f.rt) none).length * sz.lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 4 (target f.rt) none).length * sz.lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn none sz (columns 4 (target f.rt) none) (chunks sz (columns 4 (target f.rt) none).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld4R f)) = .memory ⟨f.rn,0,((columns 4 (target f.rt) none).length * sz.lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,columns_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd4R h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ (reads sz (columns 4 (target f.rt) none).length rd)

theorem ld4RPost (f : Ld4LanePost.Fields)
    (h : Site plan E pc next (.more (.ld4RPost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.ld4RPost f)).encode)
    (sz : StructureSize) (valid : Ld4LanePost.operands f = some (.replicate sz))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 4 (target f.rt) none).length * sz.lane.bytes) 1)
    (d : BitVec (((columns 4 (target f.rt) none).length * sz.lane.bytes) * 8))
    (rd : OpStep.ReadOK s x.core.V (address x f.rn) ((columns 4 (target f.rt) none).length * sz.lane.bytes) d) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (loadResult x f.rn (some f.rm) sz (columns 4 (target f.rt) none) (chunks sz (columns 4 (target f.rt) none).length d))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.ld4RPost f)) = .memory ⟨f.rn,0,((columns 4 (target f.rt) none).length * sz.lane.bytes),false,none⟩ := by
    simp only [shape,moreShape,Shape.repeated,valid,columns_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact ⟨loadView ..,d,rd⟩
  · exact stepLd4RPost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      sz valid stack _ (reads sz (columns 4 (target f.rt) none).length rd)

theorem st1 (f : St1.Fields)
    (h : Site plan E pc next (.more (.st1 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st1 f)).encode)
    (fmt : StructureShape) (valid : St1.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st1 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt1 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st1Lane (f : St1Lane.Fields)
    (h : Site plan E pc next (.more (.st1Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st1Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St1Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) l.bytes 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) l.bytes) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (withLaneStore x f.rn f.rt l e.val)) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st1Lane f)) = .memory ⟨f.rn,0,l.bytes,true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,Nat.one_mul] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt1Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack wr.writeNormalOK

theorem st1LanePost (f : St1LanePost.Fields)
    (h : Site plan E pc next (.more (.st1LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st1LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St1LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) l.bytes 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) l.bytes) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (withBase (withLaneStore x f.rn f.rt l e.val) true f.rn (afterIndex x f.rn f.rm (BitVec.ofNat 64 l.bytes)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st1LanePost f)) = .memory ⟨f.rn,0,l.bytes,true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,Nat.one_mul] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt1LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack wr.writeNormalOK

theorem st1MultiplePost (f : St1MultiplePost.Fields)
    (h : Site plan E pc next (.more (.st1MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st1MultiplePost f)).encode)
    (fmt : StructureShape) (valid : St1MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st1MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt1MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st2 (f : St2.Fields)
    (h : Site plan E pc next (.more (.st2 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st2 f)).encode)
    (fmt : StructureShape) (valid : St2.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st2 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt2 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st2Lane (f : St2Lane.Fields)
    (h : Site plan E pc next (.more (.st2Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st2Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St2Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st2Lane f)) = .memory ⟨f.rn,0,((columns 2 (target f.rt) (some e.val)).length * l.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt2Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack (writes ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length wr)

theorem st2LanePost (f : St2LanePost.Fields)
    (h : Site plan E pc next (.more (.st2LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st2LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St2LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((columns 2 (target f.rt) (some e.val)).length * l.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st2LanePost f)) = .memory ⟨f.rn,0,((columns 2 (target f.rt) (some e.val)).length * l.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt2LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack (writes ⟨true,l⟩ (columns 2 (target f.rt) (some e.val)).length wr)

theorem st2MultiplePost (f : St2MultiplePost.Fields)
    (h : Site plan E pc next (.more (.st2MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st2MultiplePost f)).encode)
    (fmt : StructureShape) (valid : St2MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st2MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt2MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st3 (f : St3.Fields)
    (h : Site plan E pc next (.more (.st3 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st3 f)).encode)
    (fmt : StructureShape) (valid : St3.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st3 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt3 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st3Lane (f : St3Lane.Fields)
    (h : Site plan E pc next (.more (.st3Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st3Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St3Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st3Lane f)) = .memory ⟨f.rn,0,((columns 3 (target f.rt) (some e.val)).length * l.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt3Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack (writes ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length wr)

theorem st3LanePost (f : St3LanePost.Fields)
    (h : Site plan E pc next (.more (.st3LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st3LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St3LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((columns 3 (target f.rt) (some e.val)).length * l.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st3LanePost f)) = .memory ⟨f.rn,0,((columns 3 (target f.rt) (some e.val)).length * l.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt3LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack (writes ⟨true,l⟩ (columns 3 (target f.rt) (some e.val)).length wr)

theorem st3MultiplePost (f : St3MultiplePost.Fields)
    (h : Site plan E pc next (.more (.st3MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st3MultiplePost f)).encode)
    (fmt : StructureShape) (valid : St3MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st3MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt3MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st4 (f : St4.Fields)
    (h : Site plan E pc next (.more (.st4 f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st4 f)).encode)
    (fmt : StructureShape) (valid : St4.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st4 f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt4 h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

theorem st4Lane (f : St4Lane.Fields)
    (h : Site plan E pc next (.more (.st4Lane f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st4Lane f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St4Lane.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn none ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st4Lane f)) = .memory ⟨f.rn,0,((columns 4 (target f.rt) (some e.val)).length * l.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt4Lane h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack (writes ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length wr)

theorem st4LanePost (f : St4LanePost.Fields)
    (h : Site plan E pc next (.more (.st4LanePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st4LanePost f)).encode)
    (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩)) (valid : St4LanePost.operands f = some (.lane l e))
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((columns 4 (target f.rt) (some e.val)).length * l.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st4LanePost f)) = .memory ⟨f.rn,0,((columns 4 (target f.rt) (some e.val)).length * l.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.lanes,valid,columns_length] <;> rfl
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt4LanePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      l e valid stack (writes ⟨true,l⟩ (columns 4 (target f.rt) (some e.val)).length wr)

theorem st4MultiplePost (f : St4MultiplePost.Fields)
    (h : Site plan E pc next (.more (.st4MultiplePost f)) 1)
    (hc : KeepsControls (Listing.Op.more (.st4MultiplePost f)).encode)
    (fmt : StructureShape) (valid : St4MultiplePost.operands f = some fmt)
    (stack : OpStep.stackOK x.core.sp f.rn)
    (span : SpanAt scope (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes) 1)
    (wr : CallSafety.Access.WriteGrant E s (address x f.rn) ((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes)) :
    SimdRecord.Contract plan E scope 1 pc next (atSnap s x)
      (atSnap s (storeResult x f.rn (some f.rm) (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)))) := by
  obtain ⟨_,after⟩ := h.after
  have sh : shape (.more (.st4MultiplePost f)) = .memory ⟨f.rn,0,((order (memorySize f.q f.size) fmt (target f.rt)).length * (memorySize f.q f.size).lane.bytes),true,none⟩ := by
    simp only [shape,moreShape,Shape.multiple,valid,order_length]
  refine SimdRecord.recordIndexed (x := x) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack (by decide) span ?_ ?_
  · exact wr.writeNormalOK
  · exact stepSt4MultiplePost h.good h.det h.mem after h.hw h.nr h.inc hc x f h.cf rfl
      fmt valid stack (writes (memorySize f.q f.size) (order (memorySize f.q f.size) fmt (target f.rt)).length wr)

end CertiFFI.Card.Entry.CallSafety.MoreSteps
end
