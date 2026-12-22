/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.WalkQuietBoth
public import IsaWitness.ModelIface.Step.Export.SveV1.L
public import IsaWitness.ModelIface.Arch.Export.UserTranslateCtrl
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.ReadControls
public import IsaWitness.Release.Export.UserReadState
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Proof.SveV1.L.Access
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.UserWalkContract
public import IsaWitness.Release.Export.UserReadMap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.ModelIface.Arch.Export.SveV1.M

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

private theorem ordinaryClass {a : BitVec 8} {m : MemoryAttributes}
    (rel : Translate.Proof.classRel a m)
    (wb : a = 0xf0#8 ∨
        ((a.extractLsb' 4 4 != 4#4 && (a.extractLsb' 4 4).getLsbD 2) = true ∧
         (a.extractLsb' 0 4 != 4#4 && (a.extractLsb' 0 4).getLsbD 2) = true)) :
    NormalWB m := by
  have nib {n : BitVec 4} (h : (n != 4#4 && n.getLsbD 2) = true) :
      Translate.Proof.ldfAttrs n = MemAttr_WB := by
    obtain ⟨ne, bit⟩ := Bool.and_eq_true_iff.mp h
    simp [Translate.Proof.ldfAttrs, bne_iff_ne.mp ne, bit]
  unfold Translate.Proof.classRel at rel
  split at rel
  · rename_i zero
    rcases wb with rfl | ⟨hi, _⟩
    · contradiction
    · rw [zero] at hi; contradiction
  unfold Translate.Proof.normalRel at rel
  obtain ⟨ty, h⟩ := rel
  split at h
  · subst a; exact absurd wb (by decide)
  split at h
  · subst a; exact absurd wb (by decide)
  split at h
  · exact ⟨ty, h.2.1, h.1⟩
  · rename_i ne
    obtain ⟨hi, lo⟩ := wb.resolve_left ne
    exact ⟨ty, h.2.1.1.trans (nib lo), h.1.1.trans (nib hi)⟩

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

theorem byteAccessScope {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) :
    ∃ c, InScopeV2 s va acc c := by
  obtain ⟨c, h⟩ := inScope_of_execInvW' ram inv va { acc with acctype := .AccessType_GPR }
    el ns (.inl rfl) plain
  exact ⟨c, (byteScope kind).mpr h⟩

variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

omit [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] in
/-- The projection to GPR establishes entry scope only. The run and the
ordered walk log below use the original SVE descriptor on both paths. -/
theorem byteWalkTrace {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (kind : acc.acctype = .AccessType_SVE) (dir : acc.read = true ∨ acc.write = true)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX)
    (ctrl : V3Scope.TScope s)
    (aligned : Bool) (u m : State) (ad : AddressDescriptor)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (run : AArch64_TranslateAddress va acc aligned 1 u = .ok ad m) :
    EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
    (IsFault ad = false → NormalWB ad.memattrs ∧
      Translate.isMMIO ad.paddress.address.toNat = false) := by
  have hu : InScopeV2 u va acc c := (byteScope kind).mpr
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      ((byteScope kind).mp scope) hr hm)
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  obtain ⟨_, _, eq, alt, halt, evs, agree, cls, frame, log, _⟩ :=
    Translate.Proof.translateAddress_with_classV2 hu hu.kind aligned 1
  rw [run] at eq
  cases eq
  have suffix : m.events.toList = u.events.toList ++ evs := by
    have h := frame.2.2.1
    unfold leafBase at h
    split at h
    · simpa only [regsAt, nf, Bool.false_eq_true, ↓reduceIte] using h
    · exact h
  rw [hmem] at halt log
  obtain ⟨pref, walk⟩ := walkEventsOfRegs ctrl hr scope.el0 (size := 1) run
  refine ⟨pref, Sve.quiet walk ?_, ?_⟩
  · rw [eventDelta_of_append suffix]
    rintro _ h pa n v k tag rfl
    have rd := IsaWitness.Std.Leak.TypedMem.read_in_walk halt log h
    have hb := takenInv_walkBacked' ram inv.1.1.2.2.2.2.2 scope.cfg
      (inv.1.1.2.2.2.2.1 va) nf pa rd 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1
  intro good
  have result := agree.2
  cases outcome : alt.outcome with
  | fault k l =>
    rw [outcome] at result
    have status : ad.fault.statuscode = k.code := result.1
    unfold IsFault at good
    rw [status] at good
    cases k <;> contradiction
  | ok pa a ng gp =>
    rw [outcome] at result cls
    obtain ⟨hn, hw⟩ := wbMap_of_execInvW wb inv va c scope.cfg _ nf dir alt halt pa a ng gp outcome
    have hv : ad.paddress.address.toNat = pa := result.2.1
    rw [hv]
    exact ⟨ordinaryClass (cls hn) hw, (takenInv_pageBacked' ram inv.1.1.2.2.2.2.2 scope.cfg
      (inv.1.1.2.2.2.2.1 va) nf halt outcome (n := 1) (by omega)).1 0 (by decide)⟩

/-- No read contract or walk premise. The observed byte is in RAM after
any hardware descriptor updates performed by this translation. -/
theorem loadSingleTrace {W : Footprint} {sX s t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8} {al pair : Bool}
    (kind : acc.acctype = .AccessType_SVE) (rd : acc.read = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : AArch64_MemSingle_read__1 va 1 acc al pair s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] ∧
    ∃ u m ad, AArch64_TranslateAddress va acc al 1 u = .ok ad m ∧
      IsFault ad = false ∧ t.mem = m.mem ∧ t.mem.get? ad.paddress.address.toNat = some v := by
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram inv
  have ctrl := readControls ram inv host
  refine loadSingleResult IsaWitness.ModelIface.Arch.readCtrlAfterWalk va acc al pair s t v
    kind (memPremises_of_execInvW' ram inv memory).noMTE2 inv.1.1.2.1.1.2.1 scope.noSPE ?_ run
  intro u m ad hr hm tr ok
  obtain ⟨p, q, result⟩ := byteWalkTrace scope kind (.inl rd) ram inv wb ctrl al u m ad hr hm tr
  exact ⟨p, q, result ok⟩

end CertiFFI.Card.Rules.Std.SveV1
