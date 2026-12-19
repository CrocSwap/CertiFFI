/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.TripleLanesDefs
public import CertiFFI.Card.Execution.Release.Export.TripleContext
public import CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
public import IsaWitness.Release.Export.UserSimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.UserTriplePut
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

variable {s x : State} {a : AccessDescriptor} {va : BitVec 64}

theorem accessOfQuery (r : ExecInv x x) (b : DataMemoryBacked x) (m : MemPremises x)
    (d : DataLoadAcc a) (ty : a.acctype = .AccessType_ASIMD) (q : ReadQ x 8 a) :
    Access x a := by
  refine ⟨r.1,b,m,d,ty,?_⟩
  intro va
  have hi : ExecInvW ([] : Footprint) x x := ⟨r,rfl⟩
  have l : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have p := l.memReadPremise_of_readQ_any (va := va) b m hi q
  rcases p with ⟨c,h,_⟩ | ⟨c,h,_⟩ | ⟨c,h,_⟩ | ⟨c,h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨c,h,_⟩
  all_goals first | exact ⟨c,h⟩ | cases h

theorem Access.kind (h : Access x a) : accessOf a true = Mem.Store.readAccess := by
  unfold accessOf
  rw [h.simd,h.data.read,h.data.write]
  rfl

private theorem clear (i : Fin 32) (hi lo : BitVec 64)
    (old : (projRegs s).vlow i = hi +++ lo) :
    structureElemPut sz 0 (readV i sz.bits s.regs) 0#64 = hi +++ 0#64 := by
  change structureElemPut sz 0 ((projRegs s).vlow i) 0#64 = _
  rw [old]
  exact IsaWitness.ModelIface.Step.Export.UserTriplePut.putZero hi lo

theorem one (h : Access x a) (e : AtLane x s) (page : LowPage x va)
    (addr : va = 0xff0#64 ∨ va = 0xff8#64) (i : Fin 32) (hi lo : BitVec 64)
    (old : (projRegs s).vlow i = hi +++ lo) :
    ∃ t, AtLane x t ∧
      (∀ j, (projRegs t).vlow j = if i = j then hi +++ 0#64 else (projRegs s).vlow j) ∧
      ∀ k, (loadStructureLane sz 0 i va a k).run s = k.run t := by
  obtain ⟨c,pa,cfg,map,ram,bound⟩ := page
  obtain ⟨d,sc⟩ := h.scope va
  cases sc.cfg.symm.trans cfg
  have mm : memOf s = memOf x := by unfold memOf; rw [e.mem]
  obtain ⟨u,run,ru,mu⟩ := readZero (e.scope sc) (e.memory h.ready h.memory) h.data
    (by rw [h.simd]; exact e.little h.ready h.back) addr
    (by rw [h.kind,mm]; exact map) (by rw [e.mem]; exact ram) bound
  obtain ⟨t,wr,mt,rt,v⟩ := writeLow i (hi +++ 0#64) u
  refine ⟨t,e.write ru mu mt rt,?_,?_⟩
  · intro j; rw [v]; simp only [projRegs,ru]
  intro k
  have put := clear i hi lo old
  have eq : (loadStructureLane sz 0 i va a k).run s =
      EStateM.bind (writeV i (fun _ => hi +++ 0#64)).run (fun _ => k.run) u := by
    simp only [loadStructureLane, Prog.run, Call.run, Mem.Call.run, sz,
      StructureLaneSize.bytes, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      run, IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts.thenProg_run, put]
    rfl
  rw [eq]
  simp only [EStateM.bind, wr]

end CertiFFI.Card.Execution.Memory.Triple
