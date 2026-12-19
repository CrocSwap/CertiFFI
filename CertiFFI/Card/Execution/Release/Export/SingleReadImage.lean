/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SingleReadImageDefs
public import CertiFFI.Card.Execution.Release.Export.OutOfRange
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicFailFrame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CutUniqueV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.OrderedCutV3
public import IsaWitness.Release.Export.UserReadMap
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutImageV3

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.Release.Instruction.Lanes.Split (ready frame)
namespace CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

theorem noSveData_of_traceNilV3 {s t : State} (h : dataVATraceV3 (eventDelta s t) = []) :
    NoSveData s t := by
  have hl := dataVATraceV3_length (eventDelta s t)
  rw [h, List.length_nil] at hl
  have h2 : dataVATraceV2 (eventDelta s t) = [] := List.length_eq_zero_iff.mp (by omega)
  exact noSveData_of_traceEq (h.trans h2.symm)

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem gb10_read_abort_frameV3 :
    ∃ (a : AccessDescriptor) (t : State), DataLoadAcc a ∧
      (Mem.Call.read (B + BitVec.ofNat 64 0) 8 a).run s0 =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s0 t ∧ dataVATraceV3 (eventDelta s0 t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  have sc := scopeAt loadScope rfl
  have load : DataLoadAcc loadAcc := ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,ab,ht⟩ := memRead2_data_quantity_fault_taken_with_terminal
    (terminal := terminal) (n := 8) (va := B) (acc := loadAcc)
    memory (by decide) rfl false (readAlignmentGuard_of_unordered sc load memory rfl)
    (by unfold inQuantity16; decide +kernel) (terminalAt sc rfl)
  refine ⟨loadAcc,t,load,read_eight_error ab,ht.2.1,ht.2.2.1,?_⟩
  intro q b seen
  rw [preserve ht q] at seen
  exact seen

/-- Out-of-range real load versus the flat load. No completed data byte,
and every byte still readable at entry already had its observed value. -/
theorem single_read_image_sat (f : State) :
    ∃ (t : State) (a : AccessDescriptor),
      CutCoupled readHandler plainAccsR plainWritesR (readProg a) s0 f ∧
      Prog.runWith (fun c => c.run) (readProg a) s0 = .error (.User (.Error_ExceptionTaken ())) t ∧
      Prog.runWith readHandler (readProg a) f = .ok () f ∧
      MemAbortCut s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] ∧ runBytes s0 t = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨a, t, -, ab, pref, trace, frame⟩ := gb10_read_abort_frameV3
  have trace := (projectionsV3_eq_V2 (noSveData_of_traceNilV3 trace)).1.symm.trans trace
  have empty : runBytes s0 t = [] := by rw [runBytes, trace]; rfl
  have cut : MemAbortCut s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] :=
    ⟨⟨pref, Nat.zero_le _, by simp [empty], rfl, fun q _ b => frame q b⟩, by decide +kernel⟩
  have hab : (Call.mem (.read (B + BitVec.ofNat 64 0) 8 a)).run s0 =
      .error (.User (.Error_ExceptionTaken ())) t := ab
  refine ⟨t, a, ?_, ?_, rfl, cut, empty, frame⟩
  · exact CutCoupled.call_abort (v := readImage f (B + BitVec.ofNat 64 0) 8)
      (g := f) (i := 0) (wr := []) (t := t) rfl hab cut ⟨[], rfl⟩
  · simp only [readProg, Prog.runWith, hab]
/-- Out-of-range real load versus the flat load. No completed data byte,
and every byte still readable at entry already had its observed value. -/
theorem single_read_image_satV3 (f : State) :
    ∃ (t : State) (a : AccessDescriptor),
      CutCoupled readHandler plainAccsR plainWritesR (readProg a) s0 f ∧
      Prog.runWith (fun c => c.run) (readProg a) s0 = .error (.User (.Error_ExceptionTaken ())) t ∧
      Prog.runWith readHandler (readProg a) f = .ok () f ∧
      NoSveData s0 t ∧ MemFaultCutV3 s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] ∧ runBytesV3 s0 t
        = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨a, t, -, ab, pref, trace, frame⟩ := gb10_read_abort_frameV3
  have ns := noSveData_of_traceNilV3 trace
  have empty3 : runBytesV3 s0 t = [] := by rw [runBytesV3, trace]; rfl
  have empty : runBytes s0 t = [] := (runBytesV3_eq ns).symm.trans empty3
  have cut : MemAbortCut s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] :=
    ⟨⟨pref, Nat.zero_le _, by simp [empty], rfl, fun q _ b => frame q b⟩, by decide +kernel⟩
  have hab : (Call.mem (.read (B + BitVec.ofNat 64 0) 8 a)).run s0 =
      .error (.User (.Error_ExceptionTaken ())) t := ab
  refine ⟨t, a, ?_, ?_, rfl, ns, (cut.toV3 ns).1, empty3, frame⟩
  · exact CutCoupled.call_abort (v := readImage f (B + BitVec.ofNat 64 0) 8)
      (g := f) (i := 0) (wr := []) (t := t) rfl hab cut ⟨[], rfl⟩
  · simp only [readProg, Prog.runWith, hab]

end CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
