/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import IsaWitness.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Frames
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import IsaWitness.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (selectedStoreBi spFaultExit spFaultRun)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.ByteStopL
open CertiFFI.Card.Rules.Std.SveV1.St1bBi
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Bytes

theorem St1bBi.finishErrorBranch {s v : State} {see : Int} (x : St1bBi.Fields) (vl : Nat)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked v) (mem : Mem.Store.MemPremises v) (inv : ExecInvW [] v v)
    (hr : s.regs = Register.SEE.set see v.regs) (hm : s.mem = v.mem)
    {ex : exception} {z : State} (ran : (St1bBi.finish x vl).run s = .error (.User ex) z) :
    ex = .Error_ExceptionTaken () ∧ EventsPrefix s z ∧ StoreFrame s.regs z ∧
      z.regs.__BranchTaken = true ∧
      ((z.mem = s.mem ∧ z.events = s.events ∧ z.regs.__BranchTaken = true) ∨
        ∃ va acc, SveAbortTrace va acc s.regs z) := by
  obtain ⟨u, seed, fr, cut⟩ := St1bBi.finishCut x vl s
  have regs : u.regs = s.regs := congrArg (·.regs) fr
  have log : u.events = s.events := congrArg (·.events) fr
  obtain ⟨back, memory, state⟩ := sveWalkFrame ram mem inv hr hm phase
  have iu : ExecInvW [] s u := TypedMem.readSame regs (congrArg (·.mem) fr) rfl state
  have kept := St1bBi.finishFaultFrame x vl s phase matched ram mem inv hr hm ex z ran
  unfold St1bBi.transfer at cut
  rcases cut with walk | ⟨_, _, sp⟩
  · rw [walk] at ran
    have run := storeRawPrefix
      (pValue (St1bBi.pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs)
      (zValue (St1bBi.zt x) vl s.regs) (St1bBi.width x) (St1bBi.lanes x vl)
      (St1bBi.address x.imm4.toInt (St1bBi.lanes x vl) (base x.rn s.regs))
      (x.rn.toNat != 31) seed back iu memory
    dsimp only at run
    rw [regs] at run
    rcases run with ⟨_, ok, _⟩ | ⟨t, va, err, pre, trace, _⟩
    · rw [ran] at ok; cases ok
    rw [ran] at err
    cases err
    obtain ⟨_, _, _, _, ctx, quiet, take⟩ := loadAbortCut state.1.1 rfl trace
    exact ⟨rfl, (EventsPrefix.of_eq log).trans pre, kept,
      IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take, .inr ⟨va, _, trace⟩⟩
  · obtain ⟨t, fault, _⟩ := spFaultExit iu.1.1.1 iu.1.1.2.1
    rw [sp, fault] at ran
    cases ran
    obtain ⟨b, el, rec, same, ctx, quiet, bad⟩ := spFaultRun iu.1.1.1 iu.1.1.2.1 fault
    have receipt := (_root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec
      u.regs._PC 0 b ctx quiet).2 _ _ bad
    obtain ⟨_, _, _, _, _, _, _, _, _, memEq, _⟩ := receipt.2
    have ev := ((takeException_events el rec _ _ b _ ctx quiet _ bad).trans same.2.2.2).trans log
    have branch := IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet bad
    exact ⟨rfl, .of_eq ev, kept, branch,
      .inl ⟨(memEq.trans same.2.1).trans (congrArg (·.mem) fr),
        ev, branch⟩⟩

theorem St1bBi.finishError {s v : State} {see : Int} (x : St1bBi.Fields) (vl : Nat)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked v) (mem : Mem.Store.MemPremises v) (inv : ExecInvW [] v v)
    (hr : s.regs = Register.SEE.set see v.regs) (hm : s.mem = v.mem)
    {ex : exception} {z : State} (ran : (St1bBi.finish x vl).run s = .error (.User ex) z) :
    ex = .Error_ExceptionTaken () ∧ EventsPrefix s z ∧ StoreFrame s.regs z ∧
      ((z.mem = s.mem ∧ z.events = s.events ∧ z.regs.__BranchTaken = true) ∨
        ∃ va acc, SveAbortTrace va acc s.regs z) := by
  obtain ⟨taken, log, frame, _, cut⟩ :=
    St1bBi.finishErrorBranch x vl phase matched ram mem inv hr hm ran
  exact ⟨taken, log, frame, cut⟩

theorem storeBiErrorBranch {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    {ex : exception} (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User ex) t) :
    let r := Register.SEE.set DeltaKey.st1bBi.desc.see s.regs
    EventsPrefix s t ∧
      ((ex = .Error_Undefined () ∧ t.regs = r ∧ t.mem = s.mem ∧ t.events = s.events) ∨
        (ex = .Error_ExceptionTaken () ∧ StoreFrame r t ∧ t.regs.__BranchTaken = true ∧
          ((t.mem = s.mem ∧ t.events = s.events ∧ t.regs.__BranchTaken = true) ∨
            ∃ va acc, SveAbortTrace va acc r t))) := by
  have path := selectedStoreBi (real := real) chip ram memory inv ready hit
  dsimp only at path
  rw [err] at path
  rcases path with stop | ⟨u, same, run⟩
  · obtain ⟨mem, log, bad | taken⟩ := CertiFFI.Card.Rules.Std.SveV1.ByteStopL.errorFrame stop
    · exact ⟨.of_eq log, .inl ⟨bad.1, bad.2, mem, log⟩⟩
    · exact ⟨.of_eq log, .inr ⟨taken.1, taken.2.1, taken.2.2, .inl ⟨mem, log, taken.2.2⟩⟩⟩
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _ inv.1.1.1)
  have matchU : MatchesChipFull gb10 u.regs := by rw [same.1]; exact chip
  let x : St1bBi.Fields := ⟨w.extractLsb' 21 2, w.extractLsb' 16 4, w.extractLsb' 10 3,
    w.extractLsb' 5 5, w.extractLsb' 0 5⟩
  obtain ⟨taken, log, frame, branch, cut⟩ :=
    St1bBi.finishErrorBranch x (SimdLength.lengthAt u.regs).toNat
    live matchU ram memory inv same.1 same.2.1 run.symm
  rw [same.1] at frame cut
  rw [same.2.1, same.2.2.2] at cut
  exact ⟨(EventsPrefix.of_eq same.2.2.2).trans log, .inr ⟨taken, frame, branch, cut⟩⟩

theorem storeBiError {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    {ex : exception} (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User ex) t) :
    let r := Register.SEE.set DeltaKey.st1bBi.desc.see s.regs
    EventsPrefix s t ∧
      ((ex = .Error_Undefined () ∧ t.regs = r ∧ t.mem = s.mem ∧ t.events = s.events) ∨
        (ex = .Error_ExceptionTaken () ∧ StoreFrame r t ∧
          ((t.mem = s.mem ∧ t.events = s.events ∧ t.regs.__BranchTaken = true) ∨
            ∃ va acc, SveAbortTrace va acc r t))) := by
  obtain ⟨log, undef | ⟨taken, frame, _, cut⟩⟩ :=
    storeBiErrorBranch chip ram memory inv ready hit err
  · exact ⟨log, .inl undef⟩
  · exact ⟨log, .inr ⟨taken, frame, cut⟩⟩

end CertiFFI.Card.Rules.Std.SveV1
