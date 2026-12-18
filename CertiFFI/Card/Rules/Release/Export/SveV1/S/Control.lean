/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Exit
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

def St1bFaultMemory (va : BitVec 64) (acc : AccessDescriptor) (u t : State) : Prop :=
  ∃ c, cfgAt u va = some c ∧
    ∃ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      (∃ kind level, alt.outcome = .fault kind level) ∧
      t.mem = applyUpdate c.ee u.mem alt.update ∧ t.tags = u.tags

theorem storeByteMemory {W : Footprint} {sX s : State}
    {va : BitVec 64} {acc : AccessDescriptor} (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    (∃ t, Mem_set va 1 acc v s = .ok () t ∧ EventsPrefix s t ∧
      ExecInvW W sX t ∧ t.regs = s.regs) ∨
    ∃ t, Mem_set va 1 acc v s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ SveAbortTrace va acc s.regs t ∧
        Register.SPESampleInFlight.get t.regs = false ∧ St1bFaultMemory va acc s t := by
  have user := inv.1.1.1.1.user
  have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
  obtain ⟨u, fr, eq⟩ := storeCall s va acc v kind
    ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩
    (bigEndian_false_of_execInvW' ram inv _ nv) (memPremises_of_execInvW' ram inv memory).lse2
  rw [eq]
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram iu
  obtain ⟨ad, m, tr, alt, halt, evs, agree, frame, _, shape⟩ :=
    Exception.translateAddress_with_fault_shapeV2 scope true 1
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have base : leafBase acc (translate c (memOf u) (accessOf acc true) va) u = u := by
    unfold leafBase
    split <;> simp [regsAt, nf]
  rw [base] at frame
  have mem := memPremises_of_execInvW' ram iu memory
  have ti := iu.1.1.2.2.2.2.2
  have cfg := (iu.1.1.2.2.2.2.1 va).symm.trans scope.cfg
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [kind]; rfl
  have success (good : IsFault ad = false) :
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ ad.paddress.address.toNat = pa := by
    have result := agree.2
    cases outcome : alt.outcome with
    | fault k l =>
      rw [outcome] at result
      unfold IsFault at good
      rw [result.1] at good
      cases k <;> contradiction
    | ok pa a g p =>
      rw [outcome] at result
      exact ⟨pa, a, g, p, rfl, result.2.1⟩
  have off (good : IsFault ad = false) : isMMIO ad.paddress.address.toNat = false := by
    obtain ⟨pa, a, g, p, ok, addr⟩ := success good
    rw [addr]
    exact (takenInv_pageBacked' ram ti scope.cfg (iu.1.1.2.2.2.2.1 va)
      data halt ok (n := 1) (by omega)).1 0 (by decide)
  have pre : EventsPrefix s m := by
    refine ⟨evs, ?_⟩
    rw [frame.2.2.1, fr.2.2.1]
  have push {t : State} {ev : Event} (log : t.events = m.events.push ev) :
      EventsPrefix s t :=
    pre.trans (EventsPrefix.of_append (δ := [ev]) (by simp [log]))
  rcases storeAlignedLog v kind mem.lse2 mem.noMTE2 iu.1.1.2.1.1.2.1 scope.noSPE
      tr frame.1 off with ⟨t, run, good, regs, tags, put, log⟩ | ⟨fail, forward⟩
  · have hr := regs.trans (frame.1.trans fr.1)
    have mid : TakenInv sX m := by
      cases h : alt.update with
      | none => exact takenInv_congr' (e := u) (by rw [frame.2.1, h]; rfl) frame.2.2.2.2.2.2 ti
      | some upd =>
        exact takenInv_update_at' ti cfg halt h frame.2.2.2.2.2.2 (by rw [frame.2.1, h])
    obtain ⟨pa, a, g, p, ok, addr⟩ := success good
    obtain ⟨b, hb, orig⟩ := (takenInv_translate' ti cfg _).2 alt halt pa a g p ok
    refine .inl ⟨t, run, push log, IsaWitness.ModelIface.Step.S3DcKit.Facts.execInvW_same_regs
      hr ?_ inv, hr⟩
    refine takenInv_store' ram mid cfg data wr hb orig (n := 1) v ?_ tags ?_
    · intro i hi
      rw [show i = 0 by omega, Nat.add_zero]
    · simp [put, addr, Mem.Store.storeBytes, List.ofFn_succ]
  · obtain ⟨hs, ha⟩ := shape fail
    obtain ⟨t, ab, log, mt, trace, idle⟩ :=
      byteAbortEntry inv.1.1 (va := va) kind (frame.1.trans fr.1) hs ha
    refine .inr ⟨t, forward _ _ ab, push log, trace, idle, c,
      (inv.1.1.2.2.2.2.1 va).trans cfg, alt, ?_, ?_, ?_, rfl⟩
    · rwa [show memOf s = memOf u by unfold memOf; rw [fr.2.1]]
    · cases out : alt.outcome with
      | fault k lvl => exact ⟨k, lvl, rfl⟩
      | ok pa a g p =>
        have result := agree.2
        rw [out] at result
        unfold IsFault at fail
        rw [result.1] at fail
        cases fail
    · rw [mt, frame.2.1, fr.2.1]

theorem storeBytePrefix {W : Footprint} {sX s : State}
    {va : BitVec 64} {acc : AccessDescriptor} (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    (∃ t, Mem_set va 1 acc v s = .ok () t ∧ EventsPrefix s t ∧
      ExecInvW W sX t ∧ t.regs = s.regs) ∨
    ∃ t, Mem_set va 1 acc v s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ SveAbortTrace va acc s.regs t ∧
        Register.SPESampleInFlight.get t.regs = false := by
  rcases storeByteMemory (va := va) v kind wr el ns plain ram inv memory with
    ok | ⟨t, err, pre, trace, idle, _⟩
  · exact .inl ok
  · exact .inr ⟨t, err, pre, trace, idle⟩

theorem storeByteControl {W : Footprint} {sX s : State}
    {va : BitVec 64} {acc : AccessDescriptor} (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    (∃ t, Mem_set va 1 acc v s = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    ∃ t, Mem_set va 1 acc v s = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false := by
  rcases storeBytePrefix (va := va) v kind wr el ns plain ram inv memory with
    ⟨t, ok, _, kept⟩ | ⟨t, bad, _, rest⟩
  · exact .inl ⟨t, ok, kept⟩
  · exact .inr ⟨t, bad, rest⟩

end CertiFFI.Card.Rules.Std.SveV1
