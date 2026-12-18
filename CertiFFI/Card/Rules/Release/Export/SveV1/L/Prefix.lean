/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FaultPost
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Step.Export.S3WriteP
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Control
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Fault
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.UserView.Export.SveV1.V
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem Bytes IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local instance] stepSupplier

open IsaWitness.Std.SimdLength

def LoadPrefixBI (ids : List Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (s z : State) : Prop :=
  ∃ done, ∃ i : Nat, ∃ rest u, ids = done ++ i :: rest ∧
    Completed (fun j => Mem_read (addr j) 1 acc) done s u ∧
    u.regs = s.regs ∧ ExecInvW [] s u ∧
    Mem_read (addr i) 1 acc u = .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace (addr i) acc s.regs z ∧ FaultPostBI (addr i) acc u z

theorem loadBadFoldBI {x s t : State} {ids done : List Nat}
    {addr : Int → BitVec 64} {acc : AccessDescriptor} {i : Nat} {e : Sail.Error exception}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked x) (inv : ExecInvW [] x s)
    (memory : Mem.Store.MemPremises x)
    (fold : ByteFold (fun j u v => ∃ b, Mem_read (addr j) 1 acc u = .ok b v)
      (fun j u v => Mem_read (addr j) 1 acc u = .error e v) ids s t done (some i)) :
    e = .User (.Error_ExceptionTaken ()) ∧ EventsPrefix s t ∧
    ∃ rest u, ids = done ++ i :: rest ∧
      Completed (fun j => Mem_read (addr j) 1 acc) done s u ∧
      u.regs = s.regs ∧ ExecInvW [] x u ∧
      Mem_read (addr i) 1 acc u = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace (addr i) acc s.regs t ∧ FaultPostBI (addr i) acc u t := by
  induction ids generalizing s done with
  | nil => cases fold
  | cons j ids ih =>
    cases fold with
    | stop run =>
      rcases loadByteFaultPost (va := addr i) kind el ns plain ram inv memory with
        ⟨_, _, ok, _⟩ | ⟨u, bad, log, trace, _, post⟩
      · cases ok.symm.trans run
      cases bad.symm.trans run
      exact ⟨rfl, log, ids, s, rfl, .nil _, rfl, inv, bad, trace, post⟩
    | next run rest =>
      obtain ⟨b, run⟩ := run
      rcases loadByteFaultPost (va := addr j) kind el ns plain ram inv memory with
        ⟨_, u, ok, log, iu, regs⟩ | ⟨_, bad, _⟩
      · cases ok.symm.trans run
        obtain ⟨eq, ep, tail, v, split, reads, rv, iv, last, trace, post⟩ := ih iu rest
        rw [regs] at trace
        exact ⟨eq, log.trans ep, tail, v, by rw [split]; rfl, .cons run reads,
          rv.trans regs, iv, last, trace, post⟩
      · cases bad.symm.trans run

theorem loadPrefixFaultBI {s z : State} {p vl : Nat} (m : BitVec p) (d : Fin 32)
    (data : BitVec 8) (init : BitVec vl) (n : Nat) (addr : Int → BitVec 64)
    {acc : AccessDescriptor} {ex : exception}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked s) (inv : ExecInvW [] s s) (mem : Mem.Store.MemPremises s)
    (err : (load m d n addr acc data init).run s = .error (.User ex) z) :
    ex = .Error_ExceptionTaken () ∧ EventsPrefix s z ∧
    LoadPrefixBI ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i) addr acc s z := by
  rcases loadFold m d n addr acc data init s with
    ⟨u, v, _, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · obtain ⟨_, _, out, _⟩ := loadWrite d v u
    cases (ok.trans out).symm.trans err
  · cases bad.symm.trans err
    obtain ⟨eq, log, rest⟩ := loadBadFoldBI (addr := addr) kind el ns plain ram inv mem fold
    cases eq
    exact ⟨rfl, log, done, i, rest⟩

theorem loadPrefixQueryBI {s z : State} {p vl : Nat} (m : BitVec p) (d : Fin 32)
    (data : BitVec 8) (init : BitVec vl) (n : Nat) (addr : Int → BitVec 64)
    {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ns : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked s) (inv : ExecInvW [] s s) (mem : Mem.Store.MemPremises s)
    (err : (load m d n addr acc data init).run s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    LoadPrefixBI ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i) addr acc s z := by
  obtain ⟨level, sec, normal⟩ := accFixed_of_execInvW' inv el ns tx
  exact (loadPrefixFaultBI m d data init n addr kind level sec ⟨normal, plain⟩
    ram inv mem err).2.2

end CertiFFI.Card.Rules.Std.SveV1
