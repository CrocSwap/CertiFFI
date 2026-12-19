/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.SveV1.B
public import IsaWitness.Forms.Export.SveV1.B.Cut
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Control
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Fold
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Mask
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Values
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

open SimdAccess SimdLength

private theorem writeControl {vl : Nat} (zt : Fin 32) (v : BitVec vl) (m : State)
    [draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [len : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts] :
    ∃ t val, (writeZ zt v).run m = .ok () t ∧ t.regs = SimdReg.updateZ zt val m.regs ∧
      t.mem = m.mem ∧ t.tags = m.tags ∧ t.events = m.events := by
  let u := BtiStep.bumpsState (lengthSites (streaming m.regs) m.regs) m
  have fr : GateFrame m u := GateFrame.bumps _ _
  have eq : (writeZ zt v).run m = (SimdReg.store zt (fun _ => v) vl).run u := by
    cases hs : streaming m.regs <;>
      simp only [writeZ, testRegs, pr.run_test, hs, ite_true, Bool.false_eq_true,
        ite_false, len.lengthSetup_run, u]
  obtain ⟨zero, choose⟩ := draw.undef_pure .bool trivial (nextLabel 514 u) (bumpState 514 u)
  rw [eq]
  simp only [SimdReg.store, SimdReg.storeWith, pr.run_choose, choose]
  refine ⟨_, SimdReg.updatedZValue u.regs._Z[zt] v vl zero, rfl, ?_, fr.2.1, trivial, fr.2.2.2⟩
  rw [← fr.1]
  rfl

private theorem loadPass {W : Footprint} {sX s t : State} {ids : List Nat}
    {addr : Int → BitVec 64} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_read (addr i) 1 acc u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t := by
  induction ids generalizing s with
  | nil => cases fold; exact ⟨inv, rfl, .refl _⟩
  | cons i ids ih =>
    cases fold with
    | next run rest =>
      obtain ⟨_, run⟩ := run
      rcases loadBytePrefix (va := addr i) kind el ns plain ram inv memory with
        ⟨_, u, ok, log, iu, regs⟩ | ⟨u, bad, _⟩
      · rw [ok] at run
        cases run
        obtain ⟨it, hr, post⟩ := ih iu rest
        exact ⟨it, hr.trans regs, log.trans post⟩
      · rw [bad] at run
        cases run

private theorem loadFail {W : Footprint} {sX s t : State} {ids done : List Nat}
    {addr : Int → BitVec 64} {acc : AccessDescriptor} {i : Nat} {e : Sail.Error exception}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun j u v => ∃ b, Mem_read (addr j) 1 acc u = .ok b v)
      (fun j u v => Mem_read (addr j) 1 acc u = .error e v) ids s t done (some i)) :
    e = .User (.Error_ExceptionTaken ()) ∧ SveAbortTrace (addr i) acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false ∧ EventsPrefix s t := by
  induction ids generalizing s done with
  | nil => cases fold
  | cons j ids ih =>
    cases fold with
    | stop run =>
      rcases loadBytePrefix (va := addr i) kind el ns plain ram inv memory with
        ⟨_, u, ok, _⟩ | ⟨u, bad, log, trace, idle⟩
      · rw [ok] at run
        cases run
      rw [bad] at run
      cases run
      exact ⟨rfl, trace, idle, log⟩
    | next run rest =>
      obtain ⟨_, run⟩ := run
      rcases loadBytePrefix (va := addr j) kind el ns plain ram inv memory with
        ⟨_, u, ok, log, iu, regs⟩ | ⟨u, bad, _⟩
      · rw [ok] at run
        cases run
        obtain ⟨eq, trace, idle, post⟩ := ih iu rest
        rw [regs] at trace
        exact ⟨eq, trace, idle, log.trans post⟩
      · rw [bad] at run
        cases run

theorem loadFoldPrefix {W : Footprint} {sX s u : State}
    {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (data : BitVec 8) (init : BitVec vl)
    (tag : Bool) (seed : AccessDescriptor) (same : u = {s with choiceOcc := u.choiceOcc})
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_LOAD false true tag seed s.regs
    let res := (load mask zt lanes addr acc data init).run u
    (∃ t m v, res = .ok () t ∧ EventsPrefix s t ∧ ExecInvW W sX m ∧ m.regs = s.regs ∧
      t.regs = SimdReg.updateZ zt v s.regs ∧ t.mem = m.mem ∧ t.tags = m.tags) ∨
    (∃ t va, ∃ a : AccessDescriptor, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ a.acctype = AccessType.AccessType_SVE ∧ SveAbortTrace va a s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) := by
  intro acc res
  have pre : EventsPrefix s u := .of_eq (congrArg (·.events) same)
  have regs : u.regs = s.regs := congrArg (·.regs) same
  have iu : ExecInvW W sX u :=
    readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) inv
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases loadFold mask zt lanes addr acc data init u with
    ⟨m, v, fold, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · obtain ⟨im, hr, log⟩ := loadPass (addr := addr) rfl el ns plain ram iu memory fold
    obtain ⟨t, val, wr, effect, mem, tags, last⟩ := writeControl zt v m
    rw [hr, regs] at effect
    exact .inl ⟨t, m, val, ok.trans wr, (pre.trans log).trans (.of_eq last),
      im, hr.trans regs, effect, mem, tags⟩
  · obtain ⟨eq, trace, idle, log⟩ := loadFail (addr := addr) rfl el ns plain ram iu memory fold
    rw [regs] at trace
    rw [eq] at bad
    exact .inr ⟨t, addr i, acc, bad, pre.trans log, rfl, trace, idle⟩

theorem loadFoldControl {W : Footprint} {sX s u : State}
    {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (data : BitVec 8) (init : BitVec vl)
    (tag : Bool) (seed : AccessDescriptor) (same : u = {s with choiceOcc := u.choiceOcc})
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_LOAD false true tag seed s.regs
    let res := (load mask zt lanes addr acc data init).run u
    (∃ t m v, res = .ok () t ∧ ExecInvW W sX m ∧ m.regs = s.regs ∧
      t.regs = SimdReg.updateZ zt v s.regs ∧ t.mem = m.mem ∧ t.tags = m.tags) ∨
    (∃ t va, ∃ a : AccessDescriptor, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      a.acctype = AccessType.AccessType_SVE ∧ SveAbortTrace va a s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) := by
  rcases loadFoldPrefix mask zt lanes addr data init tag seed same ram inv memory with
    ⟨t, m, v, run, _, rest⟩ | ⟨t, va, a, run, _, rest⟩
  · exact .inl ⟨t, m, v, run, rest⟩
  · exact .inr ⟨t, va, a, run, rest⟩


/-- Expose the failed active read as well as the successful destination write. -/
theorem loadLane {s : State} {p vl : Nat} (mask : BitVec p) (zt : Fin 32)
    (addr : Int → BitVec 64) (data : BitVec 8) (init : BitVec vl)
    (tag : Bool) (seed : AccessDescriptor) (ram : DataMemoryBacked s) (inv : ExecInvW [] s s)
    (memory : Mem.Store.MemPremises s) :
    let acc := accSVEV2 .MemOp_LOAD false true tag seed s.regs
    let res := (load mask zt p addr acc data init).run s
    (∃ t val, res = .ok () t ∧ t.regs = SimdReg.updateZ zt val s.regs) ∨
    ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      Ld1bLaneAbort mask 0 p addr acc s.regs t := by
  intro acc res
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases loadFold mask zt p addr acc data init s with
    ⟨m, v, fold, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · obtain ⟨_, hr⟩ := loadPass (addr := addr) rfl el ns plain ram inv memory fold
    obtain ⟨t, val, wr, effect, _⟩ := writeControl zt v m
    rw [hr.1] at effect
    exact .inl ⟨t, val, ok.trans wr, effect⟩
  · obtain ⟨eq, trace, _⟩ := loadFail (addr := addr) rfl el ns plain ram inv memory fold
    subst e
    obtain ⟨rest, cut⟩ := fold.cut
    have member : i ∈ (List.range' 0 p).filter (fun j : Nat => Mask.active mask 8 j) := by
      rw [cut]
      simp
    obtain ⟨bound, active⟩ := List.mem_filter.mp member
    rw [← List.range_eq_range'] at bound
    obtain ⟨u, pre, last⟩ := fold.beforeFault
    obtain ⟨_, hr⟩ := loadPass (addr := addr) rfl el ns plain ram inv memory pre
    exact .inr ⟨t, bad, i, u, Nat.zero_le _, by simpa using List.mem_range.mp bound,
      active, hr.1, last, trace⟩


theorem loadRawFold {W : Footprint} {sX s : State} {p vl : Nat}
    (mask : BitVec p) (zt : Fin 32) (lanes : Nat) (addr : Int → BitVec 64)
    (data : BitVec 8) (init : BitVec vl) (acc : AccessDescriptor)
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ss : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let res := (load mask zt lanes addr acc data init).run s
    (∃ t v, res = .ok () t ∧ t.regs = SimdReg.updateZ zt v s.regs) ∨
    ∃ t va, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t := by
  obtain ⟨level, ns, nt⟩ := accFixed_of_execInvW' inv el ss tx
  rcases loadFold mask zt lanes addr acc data init s with
    ⟨m, v, fold, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · obtain ⟨_, hr, _⟩ := loadPass (addr := addr) kind level ns ⟨nt, plain⟩ ram inv memory fold
    obtain ⟨t, val, wr, effect, _⟩ := writeControl zt v m
    rw [hr] at effect
    exact .inl ⟨t, val, ok.trans wr, effect⟩
  · obtain ⟨eq, trace, _⟩ := loadFail (addr := addr) kind level ns ⟨nt, plain⟩ ram inv memory fold
    rw [eq] at bad
    exact .inr ⟨t, addr i, bad, trace⟩

end CertiFFI.Card.Rules.Std.SveV1
