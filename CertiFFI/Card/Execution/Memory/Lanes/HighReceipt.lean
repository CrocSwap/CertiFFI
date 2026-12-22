/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.MemoryLoadTerminal
public import CertiFFI.Card.Execution.Release.Export.StructureRead
public import IsaWitness.Release.Export.UserLD2Trace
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
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate.Proof
open IsaWitness.Release.Instruction.Syndrome


theorem splitTerminal {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) (z : State) (hz : z.regs = start.regs) :
    DataAbortEntryWith (ReadTerminal start) z acc := by
  intro va fault before shape access rb
  obtain ⟨t, err, ep, proj⟩ :=
    abort_ready_terminal ready frame data z hz va fault before shape access rb
  have bregs := rb.trans hz
  have not16 : start.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  have hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts := inferInstance
  obtain ⟨el, rec, entry, v, lvl, kind, same, _, _, _, _, _, run, ht, hr, _⟩ :=
    hDA.dataAbort_take start before va fault ready frame.1.1 frame.1.2.1 frame.1.2.2 not16 bregs
      shape (by rw [access]; exact data)
  cases err.symm.trans run
  rw [bregs] at hr
  exact ⟨t, err, ep, proj, el, rec, entry, lvl, kind, same, ht, hr⟩

theorem highReceipt {u : State} (r : u.regs = start.regs) (m : u.mem = initial.mem) :
    ∃ t, Mem_read 0x1000#64 8 simd u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ReadTerminal start t := by
  have sc : InScope u 0x1000#64 simd cHigh :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      (hMF := inferInstance) cleared_scope r m
  have memory := IsaWitness.Std.Mem.Store.memPremises_regs
    IsaWitness.ModelIface.Step.Leak.L3A.Mapped.memory rfl r
  have align : IsAligned__1 0x1000#64 (8 : Nat) = true := by decide +kernel
  have im : memOf u = memOf initial := by unfold memOf; rw [m]
  have terminal := splitTerminal (acc := simd) rfl u r
  have tr := translateData_fault_taken_with_terminal (n := 8) sc (.inr rfl)
    (IsAligned__1 0x1000#64 (8 : Nat)) (by rw [align,im]; exact cleared_fault) terminal
  obtain ⟨t,err,done⟩ := memRead2_data_quantity_fault_taken_with_terminal (n := 8)
    (va := 0x1000#64) (acc := simd) memory (by decide) rfl false (by
      intro st _
      simp only [Bool.false_eq_true, ↓reduceIte, align, Bool.not_true]
      exact IsaWitness.Std.Translate.Proof.Runs.pure ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩)
    (by unfold inQuantity16; decide +kernel) tr
  exact ⟨t,Leak.read_eight_error err,done⟩

end CertiFFI.Card.Execution.Memory.Lanes.Split
