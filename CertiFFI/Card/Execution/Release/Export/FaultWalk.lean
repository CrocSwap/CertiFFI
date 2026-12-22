/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.WalkQuietBoth
public import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.Release.Export.UserWalkReadLog
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.Release.Export.UserReadAlignProjection


@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge


namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

theorem fault_walk_readyV3 {s x u : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (inv : CycleExecReady s ∧ ExecFrame s.regs)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (fr : Frame s x) {al : Bool} {n : Nat} {ad : AddressDescriptor}
    (tr : AArch64_TranslateAddress va acc al n x = .ok ad u) (fault : IsFault ad = true) :
    ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
      (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update := by
  have hx := inScope_same_regs_mem scope fr.1 fr.2.1
  obtain ⟨_, f⟩ := cfgAt_facts hx.cfg
  have step := inv.1.1
  obtain ⟨w, ans, hde, -, -⟩ := step.off.noHalt.edscr
  have hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
    obtain ⟨u, before, _⟩ := ans s ⟨rfl, rfl, rfl, rfl⟩
    have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
    rw [hr] at before
    have e := (EStateM.Result.ok.inj before).1
    subst w
    exact (db.edscrHaltFields (Register._EDSCR.get s.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)).1.symm.trans hde

  obtain ⟨_, _, he, alt, hm, evs, _, frame, accesses, shape⟩ :=
    Exception.translateAddress_with_fault_shape hx al n
  rw [tr] at he
  cases he
  have base : leafBase acc (translate c (memOf x) (accessOf acc al) va) x = x := by
    unfold leafBase
    split
    · exact regsAt_data data _ _
    · rfl
  rw [base] at frame
  have ⟨p, events⟩ := translateAddress_walkEventV3 va acc al n scope.el0 x u ad f.tlb
    (by rw [fr.1]; exact inv.1.2.1) (by rw [← host]; exact f.regime)
    (by rw [fr.1]; exact step.off.mdscr.2) (by rw [fr.1]; exact hde) tr
  have z : dataVATraceV3 (eventDelta x u) = [] := by
    refine Sve.quiet events ?_
    rw [eventDelta_of_append frame.2.2.1]
    rintro _ h pa n v k tag rfl
    have rd := IsaWitness.Std.Leak.TypedMem.read_in_walk hm accesses h
    rw [sl.reads_acc_irrel c (memOf x) (accessOf acc al) (accessOf acc true) va rfl] at rd
    exact (hx.descMem pa rd 0 (by decide)).2.1
  obtain ⟨hs, ha⟩ := shape fault
  obtain ⟨t, ab, log, mt, cfg⟩ := AtEL.dataAbort_ready inv scope host data
    (frame.1.trans fr.1) hs ha
  refine ⟨t, ab, cfg, ?_⟩
  have tail : t.events.toList = u.events.toList ++ [.takeException (some ad.fault)] := by rw [log,
    Array.toList_push]
  have q := EventsPrefix.of_append tail
  have sx := EventsPrefix.of_eq fr.2.2.1
  refine ⟨sx.trans (p.trans q), ?_, alt, ?_, ?_⟩
  · rw [EventsPrefix.eventDelta_append sx (p.trans q), EventsPrefix.eventDelta_append p q,
      dataVATraceV3_append, dataVATraceV3_append, z, eventDelta_of_append tail]
    have nil : eventDelta s x = [] := eventDelta_of_append (by rw [fr.2.2.1, List.append_nil])
    rw [nil]
    rfl
  · have eq : memOf x = memOf s := by unfold memOf; rw [fr.2.1]
    rwa [eq] at hm
  · rw [mt, frame.2.1, fr.2.1]

theorem fault_walkV3 {W : Footprint} {sX s x u : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (fr : Frame s x) {al : Bool} {n : Nat} {ad : AddressDescriptor}
    (tr : AArch64_TranslateAddress va acc al n x = .ok ad u) (fault : IsFault ad = true) :
    ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
      (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update :=
  fault_walk_readyV3 ⟨inv.1.1.1,inv.1.1.2.1⟩ scope host data fr tr fault

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c :
  Cfg}

/-- The error continuation shared by loads and stores. -/
theorem abort_terminal_readyV3
    (inv : CycleExecReady s ∧ ExecFrame s.regs) (scope : InScope s va acc c) (host : c.regime =
      .Regime_EL20)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (al : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∀ x, Frame s x → ∃ ad u,
      AArch64_TranslateAddress va acc al n x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem
          alt.update := by
  intro x fr
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with e | e <;> rw [e] <;> rfl

  have hx := inScope_same_regs_mem scope fr.1 fr.2.1
  obtain ⟨ad, u, tr, alt, member, _, agrees, _⟩ :=
    Exception.translateAddress_with_fault_shape hx al n
  have bytes : memOf x = memOf s := by unfold memOf; rw [fr.2.1]
  obtain ⟨k, l, outcome⟩ := faults alt (by simpa only [bytes] using member)
  rw [outcome] at agrees
  simp only [Agrees] at agrees
  have bad : IsFault ad = true := by
    rw [IsFault, agrees.2.1]
    cases k <;> rfl
  exact ⟨ad, u, tr, bad, fault_walk_readyV3 inv scope host data fr tr bad⟩

theorem abort_terminal_cfgV3
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (al : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∀ x, Frame s x → ∃ ad u,
      AArch64_TranslateAddress va acc al n x = .ok ad u ∧ IsFault ad = true ∧
      ∃ t, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) t ∧
        (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∃ alt ∈ (translate c (memOf s) (accessOf acc al) va).alts, t.mem = applyUpdate c.ee s.mem
          alt.update :=
  abort_terminal_readyV3 ⟨inv.1.1.1,inv.1.1.2.1⟩ scope host kind al faults

end CertiFFI.Card.Execution.Std.Leak
