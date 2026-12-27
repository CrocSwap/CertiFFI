/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FinishControl
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.V.Trap
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Base
public import IsaWitness.Release.Export.SveSp
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (storeBytePrefix storePassPrefix)
@[expose] public noncomputable section
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

theorem storeRawAccess {sX s : State} {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (width n : Nat) (addr : Int → BitVec 64) {acc : AccessDescriptor}
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ss : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false) :
    let res := (store mask src width n addr acc).run s
    (∃ t, res = .ok () t ∧ t.regs = s.regs ∧ EventsPrefix s t) ∨
    ∃ t va, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ SveAbortTrace va acc s.regs t ∧
        Register.SPESampleInFlight.get t.regs = false := by
  intro res
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv el ss tx
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, plain⟩
  have passFrame {ids : List Nat} {y : State} :=
    storePassPrefix (ids := ids) (t := y) (va := fun i => addr i)
    (src := fun i => lowByte src width i) (s := s) (acc := acc)
    (W := []) (sX := sX) kind wr el ns plain ram inv memory
  rcases storeFold mask src width n addr acc s with ⟨t, fold, ok⟩ | ⟨done, i, e, t, fold, err⟩
  · exact .inl ⟨t, ok, (passFrame fold).2⟩
  obtain ⟨u, pre, last⟩ := fold.beforeFault
  obtain ⟨iu, regs, events⟩ := passFrame pre
  change Mem_set (addr i) 1 acc (lowByte src width i) u = .error e t at last
  rcases storeBytePrefix (va := addr i) (lowByte src width i) kind wr el ns plain ram iu
      memory with ⟨_, ok, _⟩ | ⟨_, abort, more, trace, idle⟩
  · rw [ok] at last
    cases last
  rw [abort] at last
  cases last
  rw [regs] at trace
  exact .inr ⟨_, _, err, events.trans more, trace, idle⟩

theorem storeRawPrefix {sX s : State} {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (width n : Nat) (addr : Int → BitVec 64) (tag : Bool) (seed : AccessDescriptor)
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
    let res := (store mask src width n addr acc).run s
    (∃ t, res = .ok () t ∧ t.regs = s.regs ∧ EventsPrefix s t) ∨
    ∃ t va, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ SveAbortTrace va acc s.regs t ∧
        Register.SPESampleInFlight.get t.regs = false :=
  storeRawAccess mask src width n addr ram inv memory rfl rfl (.inl rfl) (.inl rfl)
    (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem storeRawControl {sX s : State} {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (width n : Nat) (addr : Int → BitVec 64) (tag : Bool) (seed : AccessDescriptor)
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
    let res := (store mask src width n addr acc).run s
    (∃ t, res = .ok () t ∧ t.regs = s.regs) ∨
    ∃ t va, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false := by
  rcases storeRawPrefix mask src width n addr tag seed ram inv memory with
    ⟨t, ok, regs, _⟩ | ⟨t, va, err, _, trace⟩
  · exact .inl ⟨t, ok, regs⟩
  · exact .inr ⟨t, va, err, trace⟩

end CertiFFI.Card.Rules.Std.SveV1
