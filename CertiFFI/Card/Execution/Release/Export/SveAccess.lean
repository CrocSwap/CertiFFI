/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.L4.IrqNoDataV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import CertiFFI.Card.Execution.Release.Export.DirectExit
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Trap
public import IsaWitness.ModelIface.Decode.Export.InstructionFacts.FormsStep.SveV1.P.BodyPath
public import IsaWitness.ModelIface.Step.Export.SveV1.M

open IsaWitness.Release.Export.Faults (availableEL2)
public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.UserView Exception
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Step.S3CallSub CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 160000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  {s t z : State} {target : BitVec 2}

variable {exc : exception}

private theorem accessEntry {rec : ExceptionRecord} (phase : CycleExecReady s)
    (noTme : featureAt s.regs .FEAT_TME = false) (same : Drive.Same s t)
    (possible : SupportsEl s target)
    (kind : rec.exceptype = .Exception_SVEAccessTrap ∨
      rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
      (target = EL2 ∧ rec.exceptype = .Exception_Uncategorized))
    (pa : rec.pavalid = false)
    (run : AArch64_TakeException target rec s.regs._PC 0 t =
      .error (.User exc) z) :
    (z.events = s.events ∧ z.mem = s.mem ∧ z.regs.__BranchTaken = true) ∧
      SveAccessReceipt s.regs z := by
  have usr := phase.1.user
  have nz : target ≠ EL0 := by rcases possible with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL s.regs target = true := by
    rcases possible with rfl | ⟨rfl, en⟩ | rfl
    · rfl
    · exact availableEL2 en
    · exact phase.2.2.1
  have enabled : target = EL2 → (el2Enabled s).1 = true := by
    rw [el2Enabled_eq_el2At' s usr.noAArch32Above usr.aa64el0]
    rcases possible with rfl | ⟨rfl, en⟩ | rfl
    · intro h; cases h
    · exact fun _ => en
    · intro h; cases h
  have ctx := Decode.exceptionEntry_ctx_of_available s t same usr
    (S4Proofs.HaltedOff.haltedAt_of_off phase.1.off) phase.2.1 noTme target nz avail enabled
  have quiet := Decode.catchQuiet_of_off s t phase.1.off same
  obtain ⟨rfl, receipt⟩ := (IsaWitness.Std.Exception.Iesb.takeException_observed target rec
    s.regs._PC 0 t ctx quiet).2 _ z run
  have ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := receipt
  have events := (takeException_events target rec _ _ t z ctx quiet _ run).trans same.2.2.2
  refine ⟨⟨events, mem.trans same.2.1,
    IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet run⟩, ?_⟩
  refine ⟨target, rec, t, same.1, kind, pa, nz, ?_, run, receipt⟩
  obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
  simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]

private theorem fpAccessEntry
    [simd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (phase : CycleExecReady s) (noTme : featureAt s.regs .FEAT_TME = false)
    (possible : SupportsEl s target)
    (run : (fpTrap target).run s = .error (.User exc) z) :
    (z.events = s.events ∧ z.mem = s.mem ∧ z.regs.__BranchTaken = true) ∧
      SveAccessReceipt s.regs z := by
  have usr := phase.1.user
  obtain ⟨_, mid, ⟨rec, el, route, pa, rfl⟩, same, eq⟩ :=
    fpTrap_handoff target s usr.noAArch32Above usr.aa64el0 usr.aarch64
  rw [simd.fpTrap_result, eq] at run
  rcases route with ⟨rfl, en, kind⟩ | ⟨rfl, kind⟩
  · exact accessEntry phase noTme same (.inr (.inl ⟨rfl, en⟩))
      (.inr (.inr ⟨rfl, kind⟩)) pa run
  · exact accessEntry phase noTme same possible (.inr (.inl kind)) pa run

private theorem vectorEntry [trap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
    [simd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (phase : CycleExecReady s) (noTme : featureAt s.regs .FEAT_TME = false)
    (possible : SupportsEl s target)
    (run : (SveAccess.enterTrap .Exception_SVEAccessTrap 0#25 target).run s =
      .error (.User exc) z) :
    (z.events = s.events ∧ z.mem = s.mem ∧ z.regs.__BranchTaken = true) ∧
      SveAccessReceipt s.regs z := by
  let rec0 : ExceptionRecord :=
    { (SimdAccess.syndrome s).1 with exceptype := .Exception_SVEAccessTrap, syndrome := 0#25 }
  let mid := (SimdAccess.syndrome s).2
  have same : Drive.Same s mid := ⟨rfl, rfl, rfl, rfl⟩
  have eq : (SveAccess.enterTrap .Exception_SVEAccessTrap 0#25 target).run s =
      AArch64_TakeException target rec0 s.regs._PC 0 mid := by
    rw [trap.enterTrap_run]
    simp only [bind, EStateM.bind, simd.exceptionSyndrome_run, IsaWitness.Std.thisInstrAddr_run]
    rfl
  exact accessEntry (rec := rec0) phase noTme same possible (.inl rfl) rfl (eq.symm.trans run)

variable [trap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
  [simd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [runFacts : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [bti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [da : IsaWitness.ModelIface.Step.S3DataAbort.Facts]

omit runFacts bti in
private theorem vectorAccessEntry (phase : CycleExecReady s)
    (noTme : featureAt s.regs .FEAT_TME = false) (possible : SupportsEl s target)
    (run : (sveTrap target).run s = .error (.User exc) z) :
    (z.events = s.events ∧ z.mem = s.mem ∧ z.regs.__BranchTaken = true) ∧
      SveAccessReceipt s.regs z := by
  unfold sveTrap routeTrap at run
  split at run
  · let after := BtiStep.bumpsState (el2Sites s.regs) s
    have same : after.regs = s.regs :=
      IsaWitness.Std.BtiStep.bumpsState_regs _ _
    have ready := da.cycleExecReady_sameRegs same phase
    have off : featureAt after.regs .FEAT_TME = false := by rw [same, noTme]
    rw [simd.askEL2_run] at run
    have bumped := GateFrame.bumps (el2Sites s.regs) s
    rw [← same, ← bumped.2.2.2, ← bumped.2.1]
    cases enabled : el2At s.regs with
    | false =>
      simp only [enabled, Bool.false_eq_true, ite_false] at run
      exact vectorEntry ready off (.inl rfl) run
    | true =>
      simp only [enabled, ite_true, testRegs, IsaWitness.Std.Prog.run_test] at run
      split at run
      · exact vectorEntry ready off (.inr (.inl ⟨rfl, by rw [same, enabled]⟩)) run
      · exact vectorEntry ready off (.inl rfl) run
  · exact vectorEntry phase noTme possible run

variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem accessTrace (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} (ran : (checkSVE .done).run s = .error (.User ex) z)
    (taken : IsExceptionTaken ex = true) :
    ex = .Error_ExceptionTaken () ∧ SveAccessReceipt s.regs z := by
  have eq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | cases taken
  subst ex
  refine ⟨rfl, ?_⟩
  obtain ⟨i, m, _⟩ := matched
  have off := m.2.2 .FEAT_SME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have tm := m.2.2 .FEAT_TME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  cases sve_prog_access_path .done s off with
  | normal t same eq => rw [eq] at ran; cases ran
  | undef t same eq => rw [eq] at ran; cases ran
  | vector t same el supported eq =>
    rw [← same]
    exact (vectorAccessEntry (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) supported (eq.symm.trans ran)).2
  | fp t same el supported eq =>
    rw [← same]
    exact (fpAccessEntry (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) supported (eq.symm.trans ran)).2

open IsaWitness.Std.BtiStep IsaWitness.Std.SimdLength

omit trap simd runFacts bti da hGpr hReg hAe hEnd hRdy hLen hGprRes hEod hProg
  [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] in
private theorem branchReceipt (phase : CycleExecReady s) (off : featureAt s.regs .FEAT_TME = false)
    (ran : AArch64_BranchTargetException (pcBits s) s =
      .error (.User exc) z) :
    (z.events = s.events ∧ z.mem = s.mem ∧ z.regs.__BranchTaken = true) ∧
      SveGateReceipt s.regs z := by
  obtain ⟨_, before, ⟨record, kind, _, _, rfl⟩, same, eq⟩ :=
    IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits s) s
      phase.1.user.el0 phase.1.user.noAArch32Above.2.2
  rw [eq] at ran
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have ctx := Decode.branchTargetEntry_ctx s before same phase.1.user phase.1.off phase.2.1 off
  have quiet := Decode.catchQuiet_of_off s before phase.1.off same
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed el record
    s.regs._PC 0 before ctx quiet).2 _ z ran).2
  have levels : el = 1#2 ∨ el = 2#2 := by unfold el undefTarget; split <;> decide
  have events := (takeException_events el record _ _ before z ctx quiet _ ran).trans same.2.2.2
  obtain ⟨rfl, proof⟩ := (IsaWitness.Std.Exception.Iesb.takeException_observed el record
    s.regs._PC 0 before ctx quiet).2 _ z ran
  have ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := proof
  refine ⟨⟨events, mem.trans same.2.1,
    IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet ran⟩, ?_⟩
  exact .inr ⟨el, record, before, same.1, levels, kind, receipt⟩

omit runFacts bti hGpr hReg hAe hEnd hRdy hLen hGprRes hEod hProg in
theorem gateBodyReceipt (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (path : BodyPath s (.error (.User (.Error_ExceptionTaken ())) z)) :
    SveGateReceipt s.regs z := by
  obtain ⟨i, m, _⟩ := matched
  have tm := m.2.2 .FEAT_TME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  cases path with
  | normal _ eq => cases eq
  | undef _ _ eq => cases eq
  | vector t same el supported eq =>
    rw [← same]
    exact .inl ((vectorAccessEntry (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) supported eq.symm).2)
  | fp t same el supported eq =>
    rw [← same]
    exact .inl ((fpAccessEntry (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) supported eq.symm).2)
  | bti t same _ eq =>
    rw [← same]
    exact (branchReceipt (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) eq.symm).2

omit runFacts bti hGpr hReg hAe hEnd hRdy hLen hGprRes hEod hProg in
theorem gateBodyBranch (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (path : BodyPath s (.error (.User (.Error_ExceptionTaken ())) z)) :
    z.regs.__BranchTaken = true := by
  obtain ⟨i, m, _⟩ := matched
  have tm := m.2.2 .FEAT_TME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  cases path with
  | normal _ eq => cases eq
  | undef _ _ eq => cases eq
  | vector t same el supported eq =>
    exact (vectorAccessEntry (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) supported eq.symm).1.2.2
  | fp t same el supported eq =>
    exact (fpAccessEntry (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) supported eq.symm).1.2.2
  | bti t same _ eq =>
    exact (branchReceipt (da.cycleExecReady_sameRegs same phase)
      (by rw [same]; exact tm) eq.symm).1.2.2

omit trap simd runFacts bti da hGpr hReg hAe hEnd hRdy hLen hGprRes hEod hProg
  [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] in
private theorem gateFeatures (matched : MatchesChipFull gb10 s.regs) :
    featureAt s.regs .FEAT_SVE = true ∧ featureAt s.regs .FEAT_SME = false := by
  obtain ⟨i, m, _⟩ := matched
  exact ⟨m.2.2 .FEAT_SVE true (by change (core i).implemented _ = _; unfold core; split <;> rfl),
    m.2.2 .FEAT_SME false (by change (core i).implemented _ = _; unfold core; split <;> rfl)⟩

theorem gateTrace (b : Bool) (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) : SveGateReceipt s.regs z := by
  obtain ⟨on, off⟩ := gateFeatures matched
  apply gateBodyReceipt phase matched
  rw [← ran]
  exact gatePath s s rfl .done b phase on off (fun u => ⟨u, rfl, rfl, rfl, id⟩)

theorem lengthGateTrace (b : Bool) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) : SveGateReceipt s.regs z := by
  obtain ⟨on, off⟩ := gateFeatures matched
  apply gateBodyReceipt phase matched
  rw [← ran]
  exact lengthPath (fun _ => .done) b s phase on off (fun _ u => ⟨u, rfl, rfl, rfl, id⟩)

open Leak IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Cycle.L3A

theorem checkErrorSafe (p : Prog) (safe : ∀ t, GateFrame s t → p.run t ≠ .error (.User exc) z)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (checkSVE p).run s = .error (.User exc) z) : z.events = s.events ∧ z.mem = s.mem ∧
        (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) := by
  obtain ⟨_, off⟩ := gateFeatures matched
  obtain ⟨i, m, _⟩ := matched
  have tm := m.2.2 .FEAT_TME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  cases framedAccessPath p s off with
  | normal t same eq =>
    exact (safe t same (eq.symm.trans ran)).elim
  | undef t same eq =>
    rw [eq] at ran
    cases ran
    exact ⟨same.2.2.2, same.2.1, by intro h; cases h⟩
  | vector t same el supported eq =>
    obtain ⟨events, mem, branch⟩ := (vectorAccessEntry (da.cycleExecReady_sameRegs same.1 phase)
      (by rw [same.1]; exact tm) supported (eq.symm.trans ran)).1
    exact ⟨events.trans same.2.2.2, mem.trans same.2.1, fun _ => branch⟩
  | fp t same el supported eq =>
    obtain ⟨events, mem, branch⟩ := (fpAccessEntry (da.cycleExecReady_sameRegs same.1 phase)
      (by rw [same.1]; exact tm) supported (eq.symm.trans ran)).1
    exact ⟨events.trans same.2.2.2, mem.trans same.2.1, fun _ => branch⟩

theorem checkErrorFrame (p : Prog) (returns : ∀ t, Finish.Returns p t)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (checkSVE p).run s = .error (.User exc) z) : z.events = s.events ∧ z.mem = s.mem ∧
        (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) := by
  refine checkErrorSafe p ?_ phase matched ran
  intro u _ err
  obtain ⟨_, ok, _⟩ := returns u
  rw [ok] at err
  cases err

theorem gateErrorSafe (b : Bool) (p : Prog)
    (safe : ∀ t, GateFrame s t → p.run t ≠ .error (.User exc) z)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (gate b (EodCases.eodW b (checkSVE p))).run s =
      .error (.User exc) z) : z.events = s.events ∧ z.mem = s.mem ∧
        (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) := by
  have on : enabled s.regs = true := by simp [enabled, (gateFeatures matched).1]
  simp only [gate, testRegs, hProg.run_test, on, ite_true, EodCases.eodW] at ran
  split at ran
  · rw [hProg.run_test] at ran
    split at ran
    · obtain ⟨e, u, eq⟩ := (hAe.ae_bte (pcBits s)).err s
      unfold EodCases.bteCall at ran
      rw [hProg.run_call] at ran
      have err : (Call.exc (.branchTargetException (pcBits s))).run s = .error e u := eq
      rw [err] at ran
      cases ran
      obtain ⟨i, m, _⟩ := matched
      have tm := m.2.2 .FEAT_TME false (by
        change (core i).implemented _ = _
        unfold core
        split <;> rfl)
      obtain ⟨events, mem, branch⟩ := (branchReceipt phase tm eq).1
      exact ⟨events, mem, fun _ => branch⟩
    · exact checkErrorSafe p safe phase matched ran
  · exact checkErrorSafe p safe phase matched ran

theorem gateErrorFrame (b : Bool) (p : Prog) (returns : ∀ t, Finish.Returns p t)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (gate b (EodCases.eodW b (checkSVE p))).run s =
      .error (.User exc) z) : z.events = s.events ∧ z.mem = s.mem ∧
        (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) := by
  refine gateErrorSafe b p ?_ phase matched ran
  intro u _ err
  obtain ⟨_, ok, _⟩ := returns u
  rw [ok] at err
  cases err

theorem lengthGateErrorSafe (b : Bool) (k : Nat → Prog)
    (safe : ∀ t, GateFrame s t →
      (k (lengthAt s.regs).toNat).run t ≠ .error (.User exc) z)
    (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s =
      .error (.User exc) z) : z.events = s.events ∧ z.mem = s.mem ∧
        (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) := by
  have frame := GateFrame.bumps (lengthSites (streaming s.regs) s.regs) s
  rw [← frame.2.2.2, ← frame.2.1]
  apply gateErrorSafe (exc := exc) b (k (lengthAt s.regs).toNat)
    (fun u h => safe u (frame.trans h))
    (da.cycleExecReady_sameRegs frame.1 phase)
    (by rw [frame.1]; exact matched)
  cases hs : streaming s.regs <;>
    simpa only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_peek, bti.bumpsState_regs] using ran

theorem lengthGateErrorFrame (b : Bool) (k : Nat → Prog)
    (returns : ∀ vl t, Finish.Returns (k vl) t) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s =
      .error (.User exc) z) : z.events = s.events ∧ z.mem = s.mem ∧
        (exc = .Error_ExceptionTaken () → z.regs.__BranchTaken = true) := by
  refine lengthGateErrorSafe b k ?_ phase matched ran
  intro u _ err
  obtain ⟨_, ok, _⟩ := returns (lengthAt s.regs).toNat u
  rw [ok] at err
  cases err

theorem checkErrorLog (p : Prog) (returns : ∀ t, Finish.Returns p t)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (checkSVE p).run s = .error (.User exc) z) : z.events = s.events :=
  (checkErrorFrame p returns phase matched ran).1

theorem gateErrorLog (b : Bool) (p : Prog) (returns : ∀ t, Finish.Returns p t)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (gate b (EodCases.eodW b (checkSVE p))).run s =
      .error (.User exc) z) : z.events = s.events :=
  (gateErrorFrame b p returns phase matched ran).1

theorem lengthGateErrorLog (b : Bool) (k : Nat → Prog)
    (returns : ∀ vl t, Finish.Returns (k vl) t) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s =
      .error (.User exc) z) : z.events = s.events :=
  (lengthGateErrorFrame b k returns phase matched ran).1

theorem checkEvents (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (checkSVE .done).run s = .error (.User exc) z) : z.events = s.events :=
  checkErrorLog .done (fun t => ⟨t, rfl, rfl, rfl, id⟩)
    phase matched ran

theorem gateLog (b : Bool) (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : (gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User exc) z) : z.events = s.events :=
  gateErrorLog b .done (fun t => ⟨t, rfl, rfl, rfl, id⟩)
    phase matched ran

theorem lengthGateLog (b : Bool) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User exc) z) : z.events = s.events :=
  lengthGateErrorLog b (fun _ => .done) (fun _ t => ⟨t, rfl, rfl, rfl, id⟩)
    phase matched ran

theorem gateEndEvents [u : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {final : State} {see : Int} {b : Bool}
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (ran : let x := {s with regs := Register.SEE.set see s.regs}
           let g := gate b (EodCases.eodW b (checkSVE .done))
           g.run x = .error (.User (.Error_ExceptionTaken ())) z ∨
           (withVL fun _ => g).run x = .error (.User (.Error_ExceptionTaken ())) z)
    (idle : Register.SPESampleInFlight.get z.regs = false) (done : userEnd z = .ok () final) :
    EventsPrefix s final ∧ NoSveData s final ∧ dataVATraceV3 (eventDelta s final) = [] := by
  have ready := u.see_ready see phase
  apply IsaWitness.ModelIface.Step.Leak.L3A.noDataV3_of_events_eq
  rw [userEnd_events idle done]
  rcases ran with bad | bad
  · have quiet := gateLog b ready matched bad
    exact quiet
  · have quiet := lengthGateLog b ready matched bad
    exact quiet

end CertiFFI.Card.Execution.Std.SveV1
