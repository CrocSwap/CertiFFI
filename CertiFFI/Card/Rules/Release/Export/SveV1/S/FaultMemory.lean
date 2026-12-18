/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Error
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Frames
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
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

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1.ByteStopL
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

open Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.SimdLength

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

@[expose] def AbortMemory (x : Fields) (s z : State) : Prop :=
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
    ∃ y seed, y.regs = Register.SEE.set DeltaKey.st1bBi.desc.see s.regs ∧
      y.mem = s.mem ∧ y.events = s.events ∧
      let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
      ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
        ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) =
          done ++ i :: rest ∧
        ByteFold (fun j a b => ∃ v, Mem_set (addr j) 1 acc (lowByte src (width x) j) a = .ok v b)
          (fun _ _ _ => False) done y u done none ∧
        u.regs = y.regs ∧ ExecInvW [] y u ∧
        Mem_set (addr i) 1 acc (lowByte src (width x) i) u =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        SveAbortTrace (addr i) acc y.regs z ∧ St1bFaultMemory (addr i) acc u z

theorem walkAbort {s y z : State} {ex : exception} (x : Fields) (seed : AccessDescriptor)
    (ram : DataMemoryBacked y) (mem : Mem.Store.MemPremises y) (inv : ExecInvW [] y y)
    (regs : y.regs = Register.SEE.set DeltaKey.st1bBi.desc.see s.regs)
    (hm : y.mem = s.mem) (he : y.events = s.events)
    (bad : (activeWalk x (lengthAt s.regs).toNat s.regs seed).run y = .error (.User ex) z) :
    ex = .Error_ExceptionTaken () ∧ AbortMemory x s z := by
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
  let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
  have run : (store m src (width x) (lanes x vl) addr acc).run y = .error (.User ex) z := by
    unfold acc
    rw [regs]
    exact bad
  have on : Mask.anyActive m (width x) = true := by
    cases h : Mask.anyActive m (width x) with
    | true => rfl
    | false =>
      have valid : width x ∈ [8,16,32,64] :=
        (by decide : ∀ q : BitVec 2,
          Sail.Int.toNatChecked (Int.shiftl 8 q.toNat) ∈ [8,16,32,64]) x.size
      rw [lanes, sve_inactive_store _ _ _ _ _ valid h,
        IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_done] at run
      cases run
  rcases storeFold m src (width x) (lanes x vl) addr acc y with
    ⟨_, _, ok⟩ | ⟨done, i, e, t, fold, err⟩
  · rw [run] at ok; cases ok
  rw [run] at err
  cases err
  obtain ⟨rest, split⟩ := fold.cut
  obtain ⟨u, pre, last⟩ := fold.beforeFault
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨iu, same⟩ := storePassAt (va := fun j => addr j) (src := fun j => lowByte src (width x) j)
    rfl rfl el ns plain ram inv mem pre
  change Mem_set (addr i) 1 acc (lowByte src (width x) i) u = .error (.User ex) z at last
  rcases storeByteMemory (va := addr i) (lowByte src (width x) i) rfl rfl el ns plain ram iu mem
    with ⟨_, good, _⟩ | ⟨_, abort, _, trace, _, effect⟩
  · rw [last] at good; cases good
  rw [last] at abort
  cases abort
  rw [same] at trace
  exact ⟨rfl, on, y, seed, regs, hm, he, done, i, rest, u, split, pre, same, iu, last,
    trace, effect⟩

end St1bBi

theorem storeBiAbortSplit {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    {ex : exception} (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User ex) t) :
    (t.mem = s.mem ∧ t.events = s.events) ∨ ex = .Error_ExceptionTaken () ∧
      ∃ x, St1bBi.encode x = w ∧ St1bBi.AbortMemory x s t := by
  have path := selectedStoreBi (real := real) chip ram memory inv ready hit
  dsimp only at path
  rw [err] at path
  rcases path with stop | ⟨u, same, run⟩
  · exact .inl ⟨stop.errorFrame.1, stop.errorFrame.2.1⟩
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _ inv.1.1.1)
  obtain ⟨x, eq⟩ := St1bBi.encode_onto w hit
  subst w
  simp only [storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4, St1bBi.field_pg,
    St1bBi.field_rn, St1bBi.field_zt] at run
  obtain ⟨y, seed, fr, cut⟩ := St1bBi.finishCut x (lengthAt u.regs).toNat u
  have regs : y.regs = u.regs := congrArg (·.regs) fr
  have yr := regs.trans same.1
  have ym : y.mem = s.mem := (congrArg (·.mem) fr).trans same.2.1
  have ye : y.events = s.events := (congrArg (·.events) fr).trans same.2.2.2
  have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs live
  obtain ⟨back, mem, state⟩ := sveWalkFrame ram memory inv yr ym phase
  rcases cut with walk | ⟨_, _, sp⟩
  · have step := walk.symm.trans run.symm
    rw [same.1] at step
    obtain ⟨taken, fault⟩ := St1bBi.walkAbort (s := s) (ex := ex) (z := t)
      x seed back mem state yr ym ye step
    exact .inr ⟨taken, x, rfl, fault⟩
  · obtain ⟨z, fault, _⟩ := spFaultExit phase state.1.1.2.1
    have bad := (run.trans sp).trans fault
    cases bad
    obtain ⟨b, el, rec, pre, ctx, quiet, entry⟩ := spFaultRun phase state.1.1.2.1 fault
    obtain ⟨_, _, _, _, _, _, _, _, _, mt, _⟩ :=
      ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec
        y.regs._PC 0 b ctx quiet).2 _ _ entry).2
    exact .inl ⟨(mt.trans pre.2.1).trans ym,
      ((takeException_events el rec _ _ b _ ctx quiet _ entry).trans pre.2.2.2).trans ye⟩

theorem storeBiAbortMemory {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    {ex : exception} (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User ex) t) :
    t.mem = s.mem ∨ ex = .Error_ExceptionTaken () ∧
      ∃ x, St1bBi.encode x = w ∧ St1bBi.AbortMemory x s t := by
  exact (storeBiAbortSplit chip ram memory inv ready hit err).imp_left And.left

end CertiFFI.Card.Rules.Std.SveV1
