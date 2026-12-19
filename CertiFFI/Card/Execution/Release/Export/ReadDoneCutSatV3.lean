/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.MappedLoadReady
public import CertiFFI.Card.Execution.Release.Export.MappedLoadTrace
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak IsaWitness.Std.Leak.TypedMem CertiFFI.Card.Execution.Std.Leak.TypedMem IsaWitness.Std.Leak.V3Scope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Release.Export.MappedLoad
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- Full V3 cut and byte agreement for the eight-byte GPR load on the mapped GB10 page. -/
theorem read_done_cut_satV3 :
    ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec 64),
      s = start ∧ ReadReady s 0#64 acc 8 false ∧ (Mem.Call.read 0#64 8 acc).run s = .ok v t ∧
      MemFaultCutV3 s t [(false, 0#64, 8)] 8 [] ∧
      ∀ i < 8, el0ReadByte? s (0#64 + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨v,t,run,regs,mem,vals,pref,h3,h2⟩ := load_trace
  refine ⟨start,t,loadAcc,v,rfl,ready,run,?_,fun i hi => (load_byte i hi).trans (vals i hi)⟩
  refine (atomicFail_cutV3_of_trace (va := 0#64) (n := 8) pref h3 h2 ?_).1
  intro q _ b seen
  have same : memOf t = memOf start := by unfold memOf; rw [mem]
  unfold el0ReadByte? at *
  rw [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    (hMF := inferInstance) start t q regs, same, mem] at seen
  exact seen

end CertiFFI.Card.Execution.Release.Export.MappedLoad
