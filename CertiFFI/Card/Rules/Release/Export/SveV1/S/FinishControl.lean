/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Control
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

theorem storePassPrefix {W : Footprint} {sX s t : State}
    {va : Nat → BitVec 64} {ids : List Nat} {src : Nat → BitVec 8} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t := by
  induction ids generalizing s with
  | nil => cases fold; exact ⟨inv, rfl, .refl _⟩
  | cons i ids ih =>
    cases fold with
    | next run rest =>
      obtain ⟨⟨⟩, run⟩ := run
      rcases storeBytePrefix (va := va i) (src i) kind wr el ns plain ram inv memory with
        ⟨u, ok, log, iu, regs⟩ | ⟨u, bad, _⟩
      · rw [ok] at run
        cases run
        obtain ⟨it, hr, post⟩ := ih iu rest
        exact ⟨it, hr.trans regs, log.trans post⟩
      · rw [bad] at run
        cases run

theorem storePassAt {W : Footprint} {sX s t : State}
    {va : Nat → BitVec 64} {ids : List Nat} {src : Nat → BitVec 8} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs := by
  obtain ⟨it, regs, _⟩ := storePassPrefix (va := va) (src := src) kind wr el ns plain ram inv
    memory fold
  exact ⟨it, regs⟩

theorem storePassControl {W : Footprint} {sX s t : State}
    {p : BytePlan} {ids : List Nat} {src : Nat → BitVec 8} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (p.va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs := by
  exact storePassAt (va := p.va) kind wr el ns plain ram inv memory fold

theorem storeFinishPrefix {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    (∃ t, res = .ok () t ∧ EventsPrefix s t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    (∃ t va acc, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) ∨
    ∃ u, u = { s with choiceOcc := u.choiceOcc } ∧
      (w.extractLsb' 5 5).toNat = 31 ∧ LdstKit.spBad s.regs = true ∧
      res = AArch64_SPAlignmentFault () u := by
  intro p res
  obtain ⟨u, seed, same, run⟩ := storeFinishRun s w imm valid
  have regs : u.regs = s.regs := congrArg (·.regs) same
  have iu : ExecInvW W sX u :=
    readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) inv
  have pre : EventsPrefix s u := .of_eq (congrArg (·.events) same)
  let tag := if imm then (w.extractLsb' 5 5).toNat != 31 else true
  let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases run with walk | fault
  · change StoreRun p (sourceByte s w p) acc u res at walk
    rcases walk with ⟨t, fold, ok⟩ | ⟨done, i, rest, m, e, t, eq, fold, last, bad⟩
    · obtain ⟨it, hr, log⟩ := storePassPrefix (va := p.va) (src := sourceByte s w p)
        rfl rfl el ns plain ram iu memory fold
      exact .inl ⟨t, ok, pre.trans log, it, hr.trans regs⟩
    obtain ⟨im, hr, log⟩ := storePassPrefix (va := p.va) (src := sourceByte s w p)
      rfl rfl el ns plain ram iu memory fold
    change Mem_set (p.va i) 1 acc (sourceByte s w p i) m = .error e t at last
    rcases storeBytePrefix (va := p.va i) (sourceByte s w p i) rfl rfl el ns plain ram im
        memory with ⟨_, ok, _⟩ | ⟨z, abort, lastLog, trace, idle⟩
    · rw [ok] at last
      cases last
    rw [abort] at last
    cases last
    rw [hr, regs] at trace
    exact .inr (.inl ⟨_, _, acc, bad, pre.trans (log.trans lastLog), rfl, trace, idle⟩)
  · exact .inr (.inr ⟨u, same, fault⟩)

theorem storeFinishControlFull {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    (∃ t, res = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    (∃ t va acc, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) ∨
    ∃ u, u = { s with choiceOcc := u.choiceOcc } ∧
      (w.extractLsb' 5 5).toNat = 31 ∧ LdstKit.spBad s.regs = true ∧
      res = AArch64_SPAlignmentFault () u := by
  rcases storeFinishPrefix w imm valid ram inv memory with
    ⟨t, ok, _, post⟩ | ⟨t, va, acc, bad, _, post⟩ | sp
  · exact .inl ⟨t, ok, post⟩
  · exact .inr (.inl ⟨t, va, acc, bad, post⟩)
  · exact .inr (.inr sp)

theorem storeFinishControlKind {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    (∃ t, res = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    (∃ t va acc, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) ∨
    ∃ u, u = { s with choiceOcc := u.choiceOcc } ∧ res = AArch64_SPAlignmentFault () u := by
  rcases storeFinishControlFull w imm valid ram inv memory with
    ok | bad | ⟨u, same, _, _, sp⟩
  · exact .inl ok
  · exact .inr (.inl bad)
  · exact .inr (.inr ⟨u, same, sp⟩)

theorem storeFinishControl {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    (∃ t, res = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    (∃ t va acc, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false) ∨
    ∃ u, u = { s with choiceOcc := u.choiceOcc } ∧ res = AArch64_SPAlignmentFault () u := by
  rcases storeFinishControlKind w imm valid ram inv memory with ok | ⟨t, va, a, bad, _, h⟩ | sp
  · exact .inl ok
  · exact .inr (.inl ⟨t, va, a, bad, h⟩)
  · exact .inr (.inr sp)

end CertiFFI.Card.Rules.Std.SveV1
