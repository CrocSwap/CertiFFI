/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.HighReceipt
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Release.Instruction.Lanes
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes.Split
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store

open Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate.Proof
open IsaWitness.Release.Instruction.Syndrome


open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

private abbrev sz : StructureSize := ⟨true,.double⟩

private theorem stepZero {x y : State} (acc : AccessDescriptor) (k : Prog)
    (h : Mem_read 0xff8#64 8 acc x = .ok 0#64 y)
    (p : structureElemPut sz 0 (readV 0 sz.bits x.regs) 0#64 = 0#128) :
    (loadStructureLane sz 0 0 0xff8#64 acc k).run x =
    EStateM.bind (writeV 0 (fun _ => 0#128)).run (fun _ => k.run) y := by
  simp only [loadStructureLane, Prog.run, Call.run, Mem.Call.run, sz,
    StructureLaneSize.bytes, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h,
    IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts.thenProg_run, p]
  rfl

theorem loopSat (finish : BitVec 64 → Prog) : ∃ (s v t : State) (acc : AccessDescriptor),
    acc.acctype = .AccessType_ASIMD ∧ (projRegs s).vlow 0 = 1#128 ∧
    (IsaWitness.Forms.Impl.LdstKit.transferLoopProg 2 true (.lane .double ⟨0, by decide⟩)
      0 0xff8#64 acc finish).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
    Mem_read 0x1000#64 8 acc v = .error (.User (.Error_ExceptionTaken ())) t ∧
    DataEntry v t ∧ CycleEpilogueReady t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
    (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨u,hr,regs,mem0⟩ := low_read
  obtain ⟨v,hw,rv,mv⟩ := Leak.Split.clearsWrite u regs
  obtain ⟨t,err,ep,proj,receipt⟩ := highReceipt rv (mv.trans mem0)
  refine ⟨initial,v,t,simd,rfl,by decide +kernel,?_,err,?_,ep,?_,?_⟩
  · change (loadStructureLane sz 0 0 0xff8#64 simd
      (loadStructureLane sz 0 1 0x1000#64 simd (finish 16#64))).run initial = _
    have put : structureElemPut sz 0 (readV 0 sz.bits initial.regs) 0#64 = 0#128 := by rfl
    rw [stepZero simd _ hr put]
    simp only [bind, EStateM.bind, hw, loadStructureLane, Prog.run, Call.run,
      Mem.Call.run, StructureLaneSize.bytes, get, getThe, MonadStateOf.get, EStateM.get, err]
  · unfold DataEntry
    rw [rv]
    exact receipt
  · obtain ⟨el,_,_,lvl,_,_,eq,_⟩ := receipt
    rw [eq]
    rcases lvl with rfl | rfl <;> decide
  · rw [proj]
    decide +kernel

end CertiFFI.Card.Execution.Memory.Lanes.Split
