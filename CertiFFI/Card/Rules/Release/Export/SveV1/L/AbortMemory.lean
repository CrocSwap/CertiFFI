/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Prefix
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
import IsaWitness.ModelIface.Step.Export.S3WriteP
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Lanes
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishBanks
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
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

@[expose] public noncomputable section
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

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open Exception.SvcDecode Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

open IsaWitness.ModelIface.Step.SveV1

open IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof.S3V2Surge

def AbortMemoryBI (a : Ld1bBi.Fields) (s z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
  let m := pValue (Ld1bBi.pg a) n s.regs
  let addr := Ld1bBi.address a.imm4.toInt n (base a.rn s.regs)
  ∃ (v : State) (seed : AccessDescriptor),
    let acc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
    v.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs ∧ v.mem = s.mem ∧
    Mask.anyActive m 8 = true ∧
    LoadPrefixBI ((List.range' 0 n).filter fun j : Nat => Mask.active m 8 j) addr acc v z

theorem loadFinishMemoryBI (a : Ld1bBi.Fields) {u : State} {ex : exception}
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (regs : u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs) (memory : u.mem = s.mem)
    (err : (Ld1bBi.finish a (lengthAt s.regs).toNat).run u = .error (.User ex) z) :
    ex = .Error_ExceptionTaken () ∧ EventsPrefix u z ∧
    ((z.mem = s.mem ∧ z.events = u.events) ∨ AbortMemoryBI a s z) := by
  obtain ⟨v, seed, init, data, eq, path⟩ := Ld1bBi.finishCut a (lengthAt s.regs).toNat u
  have rv : v.regs = u.regs := congrArg (·.regs) eq
  have mv : v.mem = u.mem := congrArg (·.mem) eq
  have ev : v.events = u.events := congrArg (·.events) eq
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready
    DeltaKey.ld1bBi.desc.see inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
    (rv.trans regs) seen
  obtain ⟨rvb, mvb, iv⟩ := sveWalkFrame ram mem inv (rv.trans regs) (mv.trans memory) live
  rcases path with walk | ⟨_, _, sp⟩
  · have bad := walk.symm.trans err
    unfold Ld1bBi.transfer at bad
    rw [← rv] at bad
    let acc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
    obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' iv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
    have addr : base a.rn v.regs = base a.rn s.regs := by rw [rv, regs]; rfl
    have pred (n : Nat) : pValue (Ld1bBi.pg a) n v.regs = pValue (Ld1bBi.pg a) n s.regs := by
      rw [rv, regs]; rfl
    rw [addr, pred] at bad
    obtain ⟨taken, log, fault⟩ := loadPrefixFaultBI _ _ data init _ _ rfl el ns
      ⟨tx, rfl, rfl, rfl, rfl, rfl⟩ rvb iv mvb bad
    refine ⟨taken, (EventsPrefix.of_eq ev).trans log,
      .inr ⟨v, seed, rv.trans regs, mv.trans memory, ?_, fault⟩⟩
    obtain ⟨done, i, rest, _, split, _⟩ := fault
    let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
    let m := pValue (Ld1bBi.pg a) n s.regs
    have hi : i ∈ ((List.range' 0 n).filter fun j : Nat => Mask.active m 8 j) := by
      rw [split]
      simp
    obtain ⟨memi, on⟩ := List.mem_filter.mp hi
    have bound : i < n := by simpa [List.mem_range'] using memi
    change Mask.anyActive m 8 = true
    cases h : Mask.anyActive m 8 with
    | true => rfl
    | false =>
      have count : n = (fdiv_int n (fdiv_int 8 8)).toNat :=
        storeScanLength (lengthAt s.regs).toNat 8 (by simp)
      have off := sve_inactive_mask m 8 h i (count ▸ bound)
      exact (Bool.false_ne_true (off.symm.trans on)).elim
  · obtain ⟨t, fault, _⟩ := spFaultExit live iv.1.1.2.1
    cases (sp.trans fault).symm.trans err
    obtain ⟨b, el, rec, same, ctx, quiet, bad⟩ := spFaultRun live iv.1.1.2.1 fault
    have receipt := (_root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec
      v.regs._PC 0 b ctx quiet).2 _ _ bad
    obtain ⟨_, _, _, _, _, _, _, _, _, memEq, _⟩ := receipt.2
    have log := ((takeException_events el rec _ _ b _ ctx quiet _ bad).trans same.2.2.2).trans ev
    exact ⟨rfl, .of_eq log, .inl ⟨memEq.trans (same.2.1.trans (mv.trans memory)), log⟩⟩

theorem loadErrorMemoryBI {ex : exception}
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ready : Ready .ld1bBi x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z) :
    EventsPrefix x z ∧ ((z.mem = x.mem ∧ z.events = x.events) ∨
      ex = .Error_ExceptionTaken () ∧ ∃ a, Ld1bBi.encode a = w ∧ AbortMemoryBI a x z) := by
  obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
  have path := loadDispatchBI (real := real) matched ram mem inv ready hit
  dsimp only at path
  rw [err] at path
  rcases path with stop | ⟨_, u, fr, run⟩
  · obtain ⟨memory, log, _⟩ := stop.errorFrame
    exact ⟨.of_eq log, .inl ⟨memory, log⟩⟩
  have len : lengthAt u.regs = lengthAt x.regs := by rw [fr.1]; rfl
  simp only [loadFinish, ite_true, Ld1bBi.field_imm4, Ld1bBi.field_pg, Ld1bBi.field_rn,
    Ld1bBi.field_zt, len] at run
  obtain ⟨taken, pre, fault⟩ := loadFinishMemoryBI a ram mem inv fr.1 fr.2.1 run.symm
  refine ⟨(EventsPrefix.of_eq fr.2.2.2).trans pre, ?_⟩
  rcases fault with ⟨memory, log⟩ | abort
  · exact .inl ⟨memory, log.trans fr.2.2.2⟩
  · exact .inr ⟨taken, a, rfl, abort⟩

end CertiFFI.Card.Rules.Std.SveV1
