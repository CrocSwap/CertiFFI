/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Raw
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Core.Export.ModelFacts

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace CertiFFI.Card.Rules.Std.SveV1
open Bytes
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def StoreFrame (r : Regs) (z : State) : Prop :=
  z.regs.PSTATE.EL ≠ EL0 ∧ z.regs.gpr = r.gpr ∧ z.regs.SP_EL0 = r.SP_EL0 ∧
  z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = r._PC ∧
  z.regs.PSTATE.N = r.PSTATE.N ∧ z.regs.PSTATE.Z = r.PSTATE.Z ∧
  z.regs.PSTATE.C = r.PSTATE.C ∧ z.regs.PSTATE.V = r.PSTATE.V

def StoreFrames (s : State) (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ t.regs = s.regs) ∨
    ∃ z, res = .error (.User (.Error_ExceptionTaken ())) z ∧ StoreFrame s.regs z

theorem storeFramesOfCut {s v : State} {p vl : Nat} {m : BitVec p} {src : BitVec vl}
    {width n : Nat} {addr : Int → BitVec 64} {tag : Bool} {seed : AccessDescriptor}
    {res : EStateM.Result (Sail.Error exception) State Unit}
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0)
    (inv : ExecInvW [] s0 s0) (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (same : v = {s with choiceOcc := v.choiceOcc})
    (cut : res = (store m src width n addr
      (accSVEV2 .MemOp_STORE false true tag seed s.regs)).run v ∨
      res = AArch64_SPAlignmentFault () v) :
    StoreFrames s res := by
  have regs : v.regs = s.regs := congrArg (·.regs) same
  obtain ⟨back, memory, i⟩ := sveWalkFrame ram mem inv hr hm phase
  have iv : ExecInvW [] s v := by
    haveI := stepSupplier
    exact Leak.TypedMem.readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) i
  rcases cut with walk | sp
  · have run := storeRawControl m src width n addr tag seed back iv memory
    dsimp only at run
    rw [regs, ← walk] at run
    rcases run with ok | ⟨t, va, fault, trace, _⟩
    · exact .inl ok
    have banks := trapBanks (.inr ⟨_, _, trace⟩)
    refine .inr ⟨t, fault, ?_, banks.1, banks.2, abortSaved trace⟩
    rcases (abortEntry trace).1 with level | level <;> rw [level] <;> decide
  · obtain ⟨t, run, _, _, level⟩ := spFaultExit iv.1.1.1 iv.1.1.2.1
    obtain ⟨z, fault, frame⟩ := spSaved v iv.1.1.1 (regs ▸ matched)
    rw [run] at fault
    cases fault
    rw [regs] at frame
    exact .inr ⟨t, sp.trans run, level, frame⟩

theorem St1bBi.finishFrames (x : St1bBi.Fields) (vl : Nat) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0)
    (inv : ExecInvW [] s0 s0) (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem) :
    StoreFrames s ((St1bBi.finish x vl).run s) := by
  obtain ⟨v, seed, same, cut⟩ := St1bBi.finishCut x vl s
  unfold St1bBi.transfer at cut
  exact storeFramesOfCut phase matched ram mem inv hr hm same
    (cut.imp_right fun h => h.2.2)

theorem St1bBr.finishFrames (x : St1bBr.Fields) (vl : Nat) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0)
    (inv : ExecInvW [] s0 s0) (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem) :
    StoreFrames s ((St1bBr.finish x vl).run s) := by
  obtain ⟨v, seed, same, cut⟩ := St1bBr.finishCut x vl s
  unfold St1bBr.transfer at cut
  exact storeFramesOfCut phase matched ram mem inv hr hm same
    (cut.imp_right fun h => h.2.2)

theorem St1bBi.finishFaultFrame (x : St1bBi.Fields) (vl : Nat) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0)
    (inv : ExecInvW [] s0 s0) (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (ex : exception) (z : State) (ran : (St1bBi.finish x vl).run s = .error (.User ex) z) :
    z.regs.PSTATE.EL ≠ EL0 ∧ z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  rcases St1bBi.finishFrames x vl s phase matched ram mem inv hr hm with
    ⟨_, ok, _⟩ | ⟨_, err, saved⟩
  · rw [ran] at ok
    cases ok
  · rw [ran] at err
    cases err
    exact saved

theorem St1bBr.finishFaultFrame (x : St1bBr.Fields) (vl : Nat) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0)
    (inv : ExecInvW [] s0 s0) (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (ex : exception) (z : State) (ran : (St1bBr.finish x vl).run s = .error (.User ex) z) :
    z.regs.PSTATE.EL ≠ EL0 ∧ z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  rcases St1bBr.finishFrames x vl s phase matched ram mem inv hr hm with
    ⟨_, ok, _⟩ | ⟨_, err, saved⟩
  · rw [ran] at ok
    cases ok
  · rw [ran] at err
    cases err
    exact saved

end CertiFFI.Card.Rules.Std.SveV1
