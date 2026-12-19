/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.TripleLoopDefs
public import CertiFFI.Card.Execution.Release.Export.TripleLanes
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

variable {s x : State} {a : AccessDescriptor} {hi0 hi1 : BitVec 64}

theorem tripleLoop (h : Access x a) (e : AtLane x s) (page : Layout x)
    (lo0 lo1 : BitVec 64) (old0 : (projRegs s).vlow 0 = hi0 +++ lo0)
    (old1 : (projRegs s).vlow 1 = hi1 +++ lo1) (finish : BitVec 64 → Prog) :
    Aborts hi0 hi1 s (IsaWitness.Forms.Impl.LdstKit.transferLoopProg 3 true
      (.lane .double ⟨0,by decide⟩) 0 0xff0#64 a finish) := by
  obtain ⟨p0,p1,c,cfg,absent⟩ := page
  obtain ⟨r,er,vr,run0⟩ := one h e p0 (.inl rfl) 0 hi0 lo0 old0
  obtain ⟨v,ev,vv,run1⟩ := one h er p1 (.inr rfl) 1 hi1 lo1 (by rw [vr]; exact old1)
  obtain ⟨d,sc⟩ := h.scope 0x1000#64
  cases sc.cfg.symm.trans cfg
  have mm : memOf v = memOf x := by unfold memOf; rw [ev.mem]
  have exec := ev.exec h.ready
  obtain ⟨u,err,⟨ep,proj,receipt⟩,t,sync⟩ :=
    readFault exec (ev.scope sc) (ev.memory h.ready h.memory) h.simd
      (by rw [h.kind,mm]; exact absent)
  have ec := DataEntry.ec24 exec receipt
  obtain ⟨el,_,_,level,_,_,eq,_⟩ := receipt
  have nz : u.regs.PSTATE.EL ≠ 0#2 := by
    rw [eq]; rcases level with rfl | rfl <;> decide
  obtain ⟨regs,_,elEq,esr⟩ := entryEnd_regs sync ep nz
  refine ⟨u,t,?_,sync,elEq ▸ nz,by rw [esr]; exact ec,?_,?_⟩
  · change (loadStructureLane sz 0 0 0xff0#64 a
      (loadStructureLane sz 0 1 0xff8#64 a
        (loadStructureLane sz 0 2 0x1000#64 a (finish 24#64)))).run s = _
    rw [run0,run1]
    simp only [loadStructureLane, Prog.run, Call.run, Mem.Call.run, sz,
      StructureLaneSize.bytes, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, err]
  · rw [regs,proj,vv]; exact vr 0
  · rw [regs,proj,vv]; rfl

end CertiFFI.Card.Execution.Memory.Triple
