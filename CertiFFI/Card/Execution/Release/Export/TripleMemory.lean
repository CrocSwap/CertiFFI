/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadCross
public import CertiFFI.Card.Execution.Release.Export.TripleMemoryDefs
public import CertiFFI.Card.Execution.Release.Export.TripleVector
public import CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
public import IsaWitness.Release.Export.UserSimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.UserZScope
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes IsaWitness.Cycle.Proof.User.Structure CertiFFI.Card.Execution.Proof.Structure
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Std.Mem IsaWitness.Std.Regime

variable {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

private theorem zeroOfBytes (v : BitVec (8*8))
    (h : ∀ i < 8, v.extractLsb' (8 * i) 8 = 0#8) : v = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun x : BitVec 8 => x.getLsbD (j%8)) (h (j/8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show j%8 < 8 by omega, decide_true, Bool.true_and,
    show 8*(j/8) + j%8 = j by omega] at e
  simpa using e

theorem readZero (sc : InScope s va acc c) (M : MemPremises s)
    (data : DataLoadAcc acc) (lo : runVal (BigEndian acc.acctype) s = some false)
    (addr : va = 0xff0#64 ∨ va = 0xff8#64) {pa : Nat}
    (page : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa, none))
    (ram : ∀ i < 8, isMMIO (pa + i) = false ∧ s.mem.get? (pa + i) = some 0#8)
    (bound : pa + 8 ≤ 2 ^ 56) :
    ∃ t, Mem_read va 8 acc s = .ok 0#64 t ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have align : IsAligned__1 va (8 : Nat) = true := by
    rcases addr with rfl | rfl <;> decide +kernel
  have q : inQuantity16 va 8 := by
    rcases addr with rfl | rfl <;> unfold inQuantity16 <;> decide +kernel
  have h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts := inferInstance
  unfold okResult at page
  split at page
  · rename_i alts
    cases page
    obtain ⟨v,t,run,alt,ha,_,_,_,_,ok,hr,hm,vals,_⟩ :=
      h.memRead2_quantitySingle_run (n := 8) false sc data M (by decide)
        q (by simp) lo (fun _ => align) (by
          intro alt ha
          rw [align,alts,List.mem_singleton] at ha
          subst alt
          exact ⟨_,_,_,_,rfl,fun i hi => (ram i hi).1,bound,fun i hi => by
            simp only [applyUpdate,(ram i hi).2]; rfl⟩)
    rw [align,alts,List.mem_singleton] at ha
    subst alt
    cases ok
    have vz : v = 0#64 := by
      apply zeroOfBytes
      intro i hi
      exact Option.some.inj ((vals i hi).symm.trans (ram i hi).2)
    subst v
    exact ⟨t,Leak.read_eight_ok run,hr,hm⟩
  · contradiction

private theorem terminal (h : ExecW s s) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (z : State) (hz : z.regs = s.regs) : DataAbortEntryWith (Finished s) z acc := by
  intro va fault before shape access rb
  obtain ⟨u,err,done⟩ := read_terminal h data z hz va fault before shape access rb
  have frame := h.2.1
  have not16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  have da : IsaWitness.ModelIface.Step.S3DataAbort.Facts := inferInstance
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,run,_,_,it,enc,_⟩ :=
    da.dataAbort_take s before va fault h.1 frame.1.1 frame.1.2.1 frame.1.2.2 not16
      (rb.trans hz) shape (by rw [access]; exact data)
  cases err.symm.trans run
  have se : IsaWitness.ModelIface.Step.S3SyncEnd.Facts := inferInstance
  obtain ⟨t,sync,_⟩ := se.syncEnd_of_epilogueReady u done.1.1 done.1.2
    (it.trans h.2.2.2.1) (.inl (enc.trans frame.2))
  exact ⟨u,err,done,t,sync⟩

theorem readFault (h : ExecW s s) (sc : InScope s 0x1000#64 acc c)
    (M : MemPremises s) (data : acc.acctype = .AccessType_ASIMD)
    (fault : ∀ a ∈ (translate c (memOf s) (accessOf acc true) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l) :
    ∃ u, Mem_read 0x1000#64 8 acc s = .error (.User (.Error_ExceptionTaken ())) u ∧
      Finished s u := by
  have align : IsAligned__1 0x1000#64 (8 : Nat) = true := by decide +kernel
  have tr := translateData_fault_taken_with_terminal (n := 8) sc (.inr data)
    (IsAligned__1 0x1000#64 (8 : Nat)) (by rw [align]; exact fault)
    (terminal (acc := acc) h (by rw [data]; rfl) s rfl)
  obtain ⟨t,err,done⟩ := memRead2_data_quantity_fault_taken_with_terminal (n := 8)
    (va := 0x1000#64) (acc := acc) M (by decide) (by simp) false (by
      intro st _
      simp only [Bool.false_eq_true, ↓reduceIte, align, Bool.not_true]
      exact IsaWitness.Std.Translate.Proof.Runs.pure ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩)
    (by unfold inQuantity16; decide +kernel) tr
  exact ⟨t,Leak.read_eight_error err,done⟩

end CertiFFI.Card.Execution.Memory.Triple
