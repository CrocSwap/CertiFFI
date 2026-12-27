/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.Memory.Internal.MpamEL0
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.FaultCases
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SysAccessProjection
public import IsaWitness.ModelIface.Step.Export.EmptyEventDelta
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.L4.IrqNoDataV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3
public import IsaWitness.ModelIface.Step.Export.UserCycleEvents
public import IsaWitness.ModelIface.Step.Export.UserWalkV3

/-! # User D1210: `DataAbortProjection` (#195), `RaiseProjection` (#196), `QueryProjection` (#201) -/

open IsaWitness.Release.Export.Proof.Effects (set_census)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open CertiFFI.Card.Execution.Proof.Faults IsaWitness.Cycle.Proof.User.Syndrome

namespace CertiFFI.Card.Execution.Release.Export.L5CProjections
set_option autoImplicit false

/-- **D1210 `QueryProjection` (Row 201)**: pure queries (`Call.query q`) whose precondition
`q.pre u.regs` holds preserve `ExecInvP W sX` and `projRegs`. -/
theorem query_runOK2P
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {β : Type} {E : State → Prop} {W : Footprint} {sX u : State}
    (hs : Faults.ExecInvP W sX u) (q : RegQuery β) (hpre : q.pre u.regs) :
    RunOK2 (Faults.ExecInvP W sX) (fun v => projRegs v = projRegs sX) E ((Call.query q).run u) := by
  obtain ⟨v, t, hrun, hr, hm, ht, _⟩ := q.declared.1 u hpre
  change RunOK2 _ _ _ (q.run u)
  rw [hrun]
  exact ⟨IsaWitness.Std.Cycle.Proof.S3V2Surge.execInvW_of_sameRegs_takenInv' hs.1 hr
    (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' hm ht hs.1.1.1.2.2.2.2.2),
    by rw [hr]; exact hs.2⟩

/-- **D1210 `RaiseProjection` (Row 196)**: pre-error preservation for raised undefined/allowed
exceptions by `ErrorQuiet` on `entryReadLocs ++ errorOrderUserLocs` and projected-quiet calls
under `ExecInvP W sX`. -/
theorem error_projection
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (sX : State) (W : Footprint) (hWd : W.Pairwise Exception.Disj)
    (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Faults.ExecInvP W sX s →
      projRegs s = projRegs sX → Q s c → ¬ Term c →
      RunOK2 (Faults.ExecInvP W sX) (fun u => projRegs u = projRegs sX) E ((c.run : SailM α) s))
    (hLast : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Faults.ExecInvP W sX s →
      projRegs s = projRegs sX → Q s c → Term c →
      RunOK2 (fun _ => True) (fun u => projRegs u = projRegs sX) E ((c.run : SailM α) s))
    (hr : ∀ e : exception, RaiseKind.of e ∈ rks → AllowedExc e ∧ IsExceptionTaken e = false)
    (p : Prog) (hQ : Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @Term p)
    (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) (hFr : p.FramesOK)
    (hA : p.CallArgs Q (fun _ => True)) {s u : State} (hs : Faults.ExecInvP W sX s)
    {e : exception} (he : p.run s = .error (.User e) u) :
    if IsExceptionTaken e then E u else projRegs u = projRegs sX := by
  have hRes := prog_errorQuiet_args
    (Is := Faults.ExecInvP W sX) (Iw := fun u => projRegs u = projRegs sX)
    (E := E) (R := Exception.Iesb.entryReadLocs ++ errorOrderUserLocs)
    (ws := ws) (Term := @Term) (Q := @Q)
    (fun g fp hfp hdis fr u hi =>
      set_census hWd g fp ⟨fun l hl => hwW l (hfp l hl), Or.inl (fun l hl => hws l (hfp l hl))⟩
        hdis fr u hi)
    (fun _ _ hr' hm' ht' hi =>
      ⟨IsaWitness.Std.Cycle.Proof.S3V2Surge.execInvW_of_sameRegs_takenInv' hi.1 hr'
        (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' hm' ht' hi.1.1.1.2.2.2.2.2),
       by rw [hr']; exact hi.2⟩)
    (fun c u hk hi hq => hCall c u hk hi (Faults.projRegs_of_execInvP hi) hq)
    (fun c u hk hi hq => hLast c u hk hi (Faults.projRegs_of_execInvP hi) hq)
    (fun ex u hk hi => by
      have ha := hr ex hk
      exact ⟨ha.1, by rw [ha.2]; exact Faults.projRegs_of_execInvP hi⟩)
    p hQ hW hC hR hCh hFr (fun _ => True) hA s hs trivial
  rw [he] at hRes
  exact hRes.2

/-- The data-abort projection and the exit level, from one derivation. -/
private theorem dataAbort_both
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {sX u : State} (hEW : ExecW sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before t : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc)
    (bregs : before.regs = u.regs)
    (hab : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t) :
    projRegs t = projRegs u ∧ t.regs.PSTATE.EL = abortTarget (el2Enabled before).1
      ((Register.HCR_EL2.get before.regs).getLsbD 27) false := by
  have phase := hEW.1
  have frame := hEW.2.1
  have user := phase.1.user
  have huserB : Debug.UserCtx before :=
    ⟨bregs.symm ▸ user.el0, bregs.symm ▸ user.aarch64, bregs.symm ▸ user.noAArch32Above,
      bregs.symm ▸ user.securityEncoding, bregs.symm ▸ user.aa64el0, bregs.symm ▸ user.pmuCounters⟩
  obtain ⟨_, mid, ⟨rec, _, _, rfl⟩, same, hEq⟩ :=
    IsaWitness.Std.Exception.dataAbort_handoff_with_record va fault before huserB shape
      (by rw [access]; exact data) (bregs.symm ▸ frame.1.2.2) (bregs.symm ▸ frame.1.1.2.2.2.2.2.1)
  let entry : State := { mid with events := mid.events.push (.takeException (some fault)) }
  have hte : take_exception (some fault) mid = .ok () entry := rfl
  have hregsE : entry.regs = u.regs := same.1.trans bregs
  let tel := abortTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have ht12 : tel = 1#2 ∨ (tel = 2#2 ∧ SimdAccess.el2At u.regs = true) := by
    have h1 := IsaWitness.Std.Mem.el2_run u.regs user.noAArch32Above user.aa64el0 u rfl
    have h2 := IsaWitness.Std.Regime.el2Enabled_run u
    rw [h1] at h2
    have hel2u : (el2Enabled u).1 = SimdAccess.el2At u.regs := (EStateM.Result.ok.inj h2).1.symm
    have heq : (el2Enabled before).1 = (el2Enabled u).1 :=
      el2Enabled_congr u before bregs user.noAArch32Above.2.2
    unfold tel abortTarget
    cases hEn : (el2Enabled before).1
    · left; cases (Register.HCR_EL2.get before.regs).getLsbD 27 <;> rfl
    · cases (Register.HCR_EL2.get before.regs).getLsbD 27
      · left; rfl
      · right; exact ⟨rfl, by rw [← hel2u, ← heq, hEn]⟩
  have hctx := IsaWitness.ModelIface.Step.S3DcVa.entryCtx_of_regs
    user phase.1.off phase.2.1 frame.1.2.1 hregsE tel ht12
  have hquiet := IsaWitness.ModelIface.Step.S3DcVa.catchQuiet_of_off phase.1.off hregsE
  have hTake : AArch64_TakeException tel rec before.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rw [hEq] at hab
    simpa only [bind, EStateM.bind, hte] using hab
  have hObs := ((Iesb.takeException_observed tel rec before.regs._PC 0 entry hctx hquiet).2
    (.Error_ExceptionTaken ()) t hTake).2
  have he : tel = 1#2 ∨ tel = 2#2 ∨ tel = 3#2 := ht12.imp_right (fun h => Or.inl h.1)
  obtain ⟨q, d, _, _, _, ps, _, _, fp, _⟩ := id hObs
  have hEL : t.regs.PSTATE.EL = tel := by
    rw [ps]
    simp only [entryPState, apply_ite ProcState.EL, ite_self]
    repeat' split <;> rfl
  refine ⟨?_, hEL⟩
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have hTake' : AArch64_TakeException tel rec entry.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) t := by
    have hpc : entry.regs._PC = before.regs._PC := by rw [hregsE, bregs]
    rwa [hpc]
  have hObs' : Iesb.Receipt Iesb.entrySub tel rec entry.regs._PC 0 entry t := by
    have hpc : entry.regs._PC = before.regs._PC := by rw [hregsE, bregs]
    rwa [hpc]
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := entry.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [hregsE]; exact user.el0) (by rw [hregsE]; exact user.aarch64) he hEL hObs' kept
    (hV.low tel rec _ _ entry hctx hquiet _ t hTake')
  rw [eq, IsaWitness.Cycle.Proof.User.projRegs_pc_el0 (by rw [hregsE]; exact user.el0),
    IsaWitness.Cycle.Proof.User.projRegs_congr hregsE]

/-- **D1210 `DataAbortProjection` (Row 195)**: projected user registers are unchanged across an
actual `AArch64_Abort` from a local memory call start, derived using ELR + `UserEntryVlow` on the
exception receipt. -/
theorem dataAbort_projection
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {sX u : State} (hEW : ExecW sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before t : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc)
    (bregs : before.regs = u.regs)
    (hab : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t) :
    projRegs t = projRegs u :=
  (dataAbort_both hEW va acc data fault before t shape access bregs hab).1

/-- **The data-abort exit level (D2376 V2g).** An actual `AArch64_Abort` from a local memory call
start ends at the routed target level `abortTarget (EL2Enabled).1 HCR_EL2.TGE false` of the abort
state `before` (EL2 exactly when EL2 is enabled and `TGE` is set; never EL3): the level
`S3DataAbort.dataAbort_take` leaves as `1 ∨ 2`. Same derivation as `dataAbort_projection`. -/
theorem dataAbort_level
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {sX u : State} (hEW : ExecW sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before t : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc)
    (bregs : before.regs = u.regs)
    (hab : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL = abortTarget (el2Enabled before).1
      ((Register.HCR_EL2.get before.regs).getLsbD 27) false :=
  (dataAbort_both hEW va acc data fault before t shape access bregs hab).2

end CertiFFI.Card.Execution.Release.Export.L5CProjections
