/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Raw
public import IsaWitness.Release.Export.SveV1.V.Byte
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.SveV1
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

theorem completedCalls {α : Type} {call : Nat → SailM α} {s t : State}
    {ids : List Nat} (fold : ByteFold (fun i u v => ∃ b, call i u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) : Completed call ids s t := by
  induction ids generalizing s with
  | nil => cases fold; exact .nil _
  | cons i ids ih =>
    cases fold with
    | next run rest =>
      obtain ⟨v, eq⟩ := run
      exact .cons eq (ih rest)

theorem storeLaneValid {s : State} {vl : Nat}
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (src : BitVec vl)
    (width : Nat) (valid : width ∈ [8,16,32,64])
    (addr : Int → BitVec 64) (tag : Bool)
    (seed : AccessDescriptor) (ram : DataMemoryBacked s) (inv : ExecInvW [] s s)
    (memory : Mem.Store.MemPremises s) :
    let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
    let n := Sail.Int.toNatChecked (Int.ediv vl width)
    let res := (store mask src width n addr acc).run s
    (∃ t, res = .ok () t ∧ t.regs = s.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      Mask.anyActive mask width = true ∧ St1bWalkTrace mask src width n addr acc s t := by
  intro acc n res
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  have passFrame {ids : List Nat} {y : State} :=
    storePassAt (ids := ids) (t := y) (va := fun i => addr i)
    (src := fun i => lowByte src width i) (s := s) (acc := acc)
    (W := []) (sX := s) rfl rfl el ns plain ram inv memory
  rcases storeFold mask src width n addr acc s with ⟨t, fold, ok⟩ | ⟨done, i, e, t, fold, err⟩
  · exact .inl ⟨t, ok, (passFrame fold).2⟩
  have active : Mask.anyActive mask width = true := by
    cases h : Mask.anyActive mask width with
    | true => rfl
    | false =>
      have empty := sve_inactive_store mask src width addr acc valid h
      rw [empty, IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_done] at err
      cases err
  obtain ⟨rest, cut⟩ := fold.cut
  obtain ⟨u, pre, last⟩ := fold.beforeFault
  obtain ⟨iu, regs⟩ := passFrame pre
  change Mem_set (addr i) 1 acc (lowByte src width i) u = .error e t at last
  rcases storeByteControl (va := addr i) (lowByte src width i) rfl rfl el ns plain ram iu
      memory with ⟨_, ok, _⟩ | ⟨z, abort, trace, _⟩
  · rw [ok] at last
    cases last
  rw [abort] at last
  cases last
  rw [regs] at trace
  refine .inr ⟨_, err, active, done, i, rest, u, cut, ?_, regs, iu, abort, trace⟩
  exact completedCalls pre

theorem storeLane {s : State} {vl : Nat}
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (src : BitVec vl)
    (width : Nat) (byte : width = 8) (addr : Int → BitVec 64) (tag : Bool)
    (seed : AccessDescriptor) (ram : DataMemoryBacked s) (inv : ExecInvW [] s s)
    (memory : Mem.Store.MemPremises s) :
    let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
    let n := Sail.Int.toNatChecked (Int.ediv vl width)
    let res := (store mask src width n addr acc).run s
    (∃ t, res = .ok () t ∧ t.regs = s.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      Mask.anyActive mask width = true ∧ St1bWalkTrace mask src width n addr acc s t :=
  storeLaneValid mask src width (by rw [byte]; simp) addr tag seed ram inv memory

end CertiFFI.Card.Rules.Std.SveV1
