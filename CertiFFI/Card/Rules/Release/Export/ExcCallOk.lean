/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Handoff
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.BeforeEntry
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Terminal
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserOk
public import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Export.UserSpAlign
public import IsaWitness.ModelIface.Step.Export.UserSvcObserver
public import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
public import IsaWitness.ModelIface.Step.Export.HalfA4
/-!
# Exception-shaped call kinds on the cycle's own paths (`ExcCallOk`, D1746 option 2b)

`ExcCallOk S P k` (`Cycle/Interface/ProgramRunUserOk`) for the exception-shaped call kinds, for any
call scope `S` and any call-site precondition `P` that gives `ExcCtx` (the user context
`Debug.Off ∧ Debug.UserCtx` and `ExecFrame`, which is `entryTerminal`'s hypothesis set without
`haveEL EL3`): from such a state the call never returns normally, and its error is
`ExceptionTaken` at the routed target level (EL1, or EL2 with EL2 enabled), so never SEE and
never at EL0. The footprint is `[]`: under `Debug.Off` nothing halts (`haltedAt = false`,
`CatchQuiet`).

Route: the kind's handoff (`branchTargetException_handoff_with_record`, `S3CallSub.spAlign_handoff`)
to `AArch64_TakeException el rec _PC 0`, then the E1 receipt (`takeException_el0_taken`,
`takeException_observed`), as `SveV1.entryTerminal` does (`entryTakenAt` is its taken case over the
explicit entry data).

Kinds: `branchTargetException` (784 inventory forms; every form's BTI check), `spAlignmentFault`
(213), for any scope; `fpAccessTrap` (482) and `takeException` (464), whose target level the scope
must bound (`LandScopeQ357S` is `True` on `.exc` calls), for a call-site scope giving the census's
`PartTakenQ` (`Scall := S ∧ PartTakenQ`, `CycleKeepsUserSplit`).
Rare kinds: `softwareBreakpoint` and `checkSupervisorTrap` (no trap: registers unchanged) for any
scope; `systemAccessTrap` under `PartTakenQ`; `callSupervisor` (SVC) at a call site that is also
Non-secure (`ExcCtx ∧ NonSecureCycle`). Not covered: `alignmentAbort`.

GCS calls: `gcsPop` and `gcsPush` are unreachable at a call site with `ExcCtx` under a call-site
scope giving `PartTakenQ`: the census scope requires `gcsPushAt = true`, while `ExecFrame`'s
synchronous entry configuration has FEAT_GCS not implemented (`gcsPushAtOff`). So
`CallOkUnder … []` holds vacuously (`callOk_gcsPop`, `callOk_gcsPush`).
-/
public section
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Rules.Release.Export.ExcCallOk
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1 CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

public section

theorem seeSetGet (r : Regs) : Register.SEE.set (Register.SEE.get r) r = r := by
  show { r with bank_Int := RegMap.set r.bank_Int .SEE (r.bank_Int .SEE) } = r
  have : RegMap.set r.bank_Int .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext k'; simp only [RegMap.set]; split <;> simp_all
  rw [this]

theorem entryTakenAt {s t : State} {idx : Int} {el : BitVec 2} {rec : ExceptionRecord}
    (step : Debug.Off s ∧ Debug.UserCtx s) (frame : ExecFrame s.regs)
    (same : t.regs = Register.SEE.set idx s.regs)
    (pos : el = EL1 ∨ (el = EL2 ∧ IsaWitness.Std.SimdAccess.el2At t.regs = true) ∨ el = EL3)
    (el3 : el = EL3 → haveEL s.regs EL3 = true)
    (kind : EntryLivenessKindExt rec.exceptype) (pa : rec.pavalid = false) :
    ∃ u, AArch64_TakeException el rec t.regs._PC 0 t = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ EL0 := by
  haveI := stepSupplier
  obtain ⟨user, halt, quiet, btt⟩ := userAtSee step same
  have cfg : ExecFrame t.regs := by rw [same]; exact frame
  have nz : el ≠ EL0 := by rcases pos with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL t.regs el = true := by
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · rfl
    · exact availableEL2 h
    · rw [same]; exact el3 rfl
  have enabled : el = EL2 → (el2Enabled t).1 = true := by
    rw [IsaWitness.Std.SimdAccess.el2EnabledSites t user.noAArch32Above user.aa64el0]
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · intro h; cases h
    · exact fun _ => h
    · intro h; cases h
  have ctx := Decode.bti_exceptionEntry_ctx_of_available t t ⟨rfl, rfl, rfl, rfl⟩ user
    halt cfg.1.1.2.2.2.2.1 cfg.1.2.1 el nz avail enabled
  have enc : t.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [show t.regs.__ThisInstrEnc = .__A64 from cfg.2]
    intro h; cases h
  have taken : ∃ u, AArch64_TakeException el rec t.regs._PC 0 t =
      .error (.User (.Error_ExceptionTaken ())) u := by
    rcases kind with hk | hk
    · exact IsaWitness.Std.Exception.takeException_el0_taken
        el rec _ _ t ctx quiet user.el0 cfg.1.1 ⟨hk, fun _ => enc, pa⟩
    · exact IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme
        el rec _ _ t ctx quiet user.el0 cfg.1.1 enc hk pa
  obtain ⟨u, ran⟩ := taken
  refine ⟨u, ran, ?_⟩
  · have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec _ _ t ctx quiet).2 _ _ ran).2
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    have level : u.regs.PSTATE.EL = el := by
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    rw [level]; exact nz


/-- `entryTakenAt` for any preferred return address and vector offset. -/
theorem entryTakenAtRet {s t : State} {idx : Int} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int}
    (step : Debug.Off s ∧ Debug.UserCtx s) (frame : ExecFrame s.regs)
    (same : t.regs = Register.SEE.set idx s.regs)
    (pos : el = EL1 ∨ (el = EL2 ∧ IsaWitness.Std.SimdAccess.el2At t.regs = true) ∨ el = EL3)
    (el3 : el = EL3 → haveEL s.regs EL3 = true)
    (kind : EntryLivenessKindExt rec.exceptype) (pa : rec.pavalid = false) :
    ∃ u, AArch64_TakeException el rec ret off t =
      .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ EL0 := by
  haveI := stepSupplier
  obtain ⟨user, halt, quiet, btt⟩ := userAtSee step same
  have cfg : ExecFrame t.regs := by rw [same]; exact frame
  have nz : el ≠ EL0 := by rcases pos with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL t.regs el = true := by
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · rfl
    · exact availableEL2 h
    · rw [same]; exact el3 rfl
  have enabled : el = EL2 → (el2Enabled t).1 = true := by
    rw [IsaWitness.Std.SimdAccess.el2EnabledSites t user.noAArch32Above user.aa64el0]
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · intro h; cases h
    · exact fun _ => h
    · intro h; cases h
  have ctx := Decode.bti_exceptionEntry_ctx_of_available t t ⟨rfl, rfl, rfl, rfl⟩ user
    halt cfg.1.1.2.2.2.2.1 cfg.1.2.1 el nz avail enabled
  have enc : t.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [show t.regs.__ThisInstrEnc = .__A64 from cfg.2]
    intro h; cases h
  have taken : ∃ u, AArch64_TakeException el rec ret off t =
      .error (.User (.Error_ExceptionTaken ())) u := by
    rcases kind with hk | hk
    · exact IsaWitness.Std.Exception.takeException_el0_taken
        el rec _ _ t ctx quiet user.el0 cfg.1.1 ⟨hk, fun _ => enc, pa⟩
    · exact IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme
        el rec _ _ t ctx quiet user.el0 cfg.1.1 enc hk pa
  obtain ⟨u, ran⟩ := taken
  refine ⟨u, ran, ?_⟩
  · have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec _ _ t ctx quiet).2 _ _ ran).2
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    have level : u.regs.PSTATE.EL = el := by
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    rw [level]; exact nz

/-- The call-site context of the exception-shaped kinds: `entryTerminal`'s hypotheses without
`haveEL EL3` (no EL3 target here; an EL3 route brings its own `hasEL3` from the call scope). -/
@[expose] def ExcCtx (s : State) : Prop :=
  (Debug.Off s ∧ Debug.UserCtx s) ∧ ExecFrame s.regs

/-- Introduction for `ExcCtx` (its body is not exposed to importing modules). -/
theorem excCtx_of {s : State} (hOff : Debug.Off s) (hU : Debug.UserCtx s) (hE : ExecFrame s.regs) :
    ExcCtx s :=
  ⟨⟨hOff, hU⟩, hE⟩

/-- `ExcCtx` unfolded, for importing modules. -/
theorem excCtx_iff {s : State} :
    ExcCtx s ↔ (Debug.Off s ∧ Debug.UserCtx s) ∧ ExecFrame s.regs :=
  Iff.rfl

theorem excCallOk_bti (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s) : IsaWitness.Std.Cycle.ExcCallOk S P .branchTargetException := by
  intro α c hk s _ hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | branchTargetException va =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      obtain ⟨next, entry, ⟨rec, hty, _, hpa, hNext⟩, fr, lead⟩ :=
        branchTargetException_handoff_with_record va s user.el0 user.noAArch32Above.2.2
      let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
      have levels : target = EL1 ∨ target = EL2 := by
        unfold target; rw [undefTarget_eq]; split <;> simp
      have hEl2 : target = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
      have pos : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At entry.regs = true) ∨
          target = EL3 := by
        rw [fr.1]
        rcases levels with h | h
        · exact .inl h
        · rw [IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0] at hEl2
          exact .inr (.inl ⟨h, hEl2 h⟩)
      have no3 : target = EL3 → haveEL s.regs EL3 = true := by
        intro h3; rcases levels with h | h <;> rw [h] at h3 <;> cases h3
      obtain ⟨u, hu, hel⟩ := entryTakenAt step frame (fr.1.trans same) pos no3
        (.inl (.inl (by simp [hty, EntryReportKind]))) hpa
      have run : AArch64_BranchTargetException va s =
          .error (.User (.Error_ExceptionTaken ())) u := by
        rw [lead, hNext, ← hu, fr.1]
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_BranchTargetException va s = _ at h
        rw [run] at h; cases h
      · change AArch64_BranchTargetException va s = _ at h
        rw [run] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

theorem excCallOk_spAlign (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s) : IsaWitness.Std.Cycle.ExcCallOk S P .spAlignmentFault := by
  intro α c hk s _ hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | spAlignmentFault =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      obtain ⟨next, entry, ⟨rec, hty, hpa, hNext⟩, fr, lead⟩ :=
        IsaWitness.ModelIface.Step.S3CallSub.spAlign_handoff s user.el0 user.noAArch32Above
          user.aa64el0
      let tg := if (SimdAccess.el2At s.regs && SimdAccess.hcrTge s.regs) = true
        then EL2 else EL1
      have pos : tg = EL1 ∨ (tg = EL2 ∧ SimdAccess.el2At entry.regs = true) ∨ tg = EL3 := by
        rw [fr.1]
        by_cases h : (SimdAccess.el2At s.regs && SimdAccess.hcrTge s.regs) = true
        · have e2 : tg = EL2 := by simp only [tg, h, ite_true]
          exact .inr (.inl ⟨e2, ((Bool.and_eq_true _ _).mp h).1⟩)
        · have e1 : tg = EL1 := by simp only [tg, h]; rfl
          exact .inl e1
      have no3 : tg = EL3 → haveEL s.regs EL3 = true := by
        intro h3
        by_cases h : (SimdAccess.el2At s.regs && SimdAccess.hcrTge s.regs) = true
        · simp only [tg, h, ite_true] at h3; cases h3
        · simp only [tg, h] at h3; cases h3
      obtain ⟨u, hu, hel⟩ := entryTakenAt step frame (fr.1.trans same) pos no3
        (.inl (.inl (by simp [hty, EntryReportKind]))) hpa
      have run : AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) u := by
        rw [lead, hNext, ← hu, fr.1]
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_SPAlignmentFault () s = _ at h
        rw [run] at h; cases h
      · change AArch64_SPAlignmentFault () s = _ at h
        rw [run] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

end
/-- `entryTakenAt` for a direct `AArch64_TakeException el rec ret off` from the call-site state
itself (any preferred return and vector offset). -/
theorem entryTakenGen {s : State} {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int}
    (step : Debug.Off s ∧ Debug.UserCtx s) (frame : ExecFrame s.regs)
    (el3 : el = EL3 → haveEL s.regs EL3 = true)
    (pos : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3)
    (kind : EntryLivenessKindExt rec.exceptype) (pa : rec.pavalid = false) :
    ∃ u, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ EL0 := by
  haveI := stepSupplier
  have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
    (seeSetGet s.regs).symm
  obtain ⟨user, halt, quiet, btt⟩ := userAtSee step same
  have cfg : ExecFrame s.regs := frame
  have nz : el ≠ EL0 := by rcases pos with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL s.regs el = true := by
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · rfl
    · exact availableEL2 h
    · exact el3 rfl
  have enabled : el = EL2 → (el2Enabled s).1 = true := by
    rw [IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · intro h; cases h
    · exact fun _ => h
    · intro h; cases h
  have ctx := Decode.bti_exceptionEntry_ctx_of_available s s ⟨rfl, rfl, rfl, rfl⟩ user
    halt cfg.1.1.2.2.2.2.1 cfg.1.2.1 el nz avail enabled
  have enc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [show s.regs.__ThisInstrEnc = .__A64 from cfg.2]
    intro h; cases h
  have taken : ∃ u, AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) u := by
    rcases kind with hk | hk
    · exact IsaWitness.Std.Exception.takeException_el0_taken
        el rec _ _ s ctx quiet user.el0 cfg.1.1 ⟨hk, fun _ => enc, pa⟩
    · exact IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme
        el rec _ _ s ctx quiet user.el0 cfg.1.1 enc hk pa
  obtain ⟨u, ran⟩ := taken
  refine ⟨u, ran, ?_⟩
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec _ _ s ctx quiet).2 _ _ ran).2
  obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
  have level : u.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  rw [level]; exact nz

/-- The census scope's route for an exception call that may target EL3: the EL3 routes state that
EL3 is implemented (`hasEL3`), which is `haveEL EL3` without AArch32 above EL0. -/
theorem el3Avail {s : State} (h32 : noAArch32Above s.regs) (h : SimdAccess.hasEL3 s.regs = true) :
    haveEL s.regs EL3 = true := by
  rw [IsaWitness.Std.SimdAccess.haveEL3_eq _ h32]; exact h

/-- `fpAccessTrap el`: the call-site scope gives the census's `PartTakenQ` (`ExcCallPremise`: EL1,
or EL2 with EL2 enabled; or the EL3 trap with EL3 implemented). -/
theorem excCallOk_fp (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s)
    (hS : ∀ {α : Type} (s : State) (c : Call α), S s c → PartTakenQ s c) :
    IsaWitness.Std.Cycle.ExcCallOk S P .fpAccessTrap := by
  intro α c hk s hsc hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | fpAccessTrap el =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      have q : ExcCallPremise s (.fpAccessTrap el) ∨ EL3TrapCallR s (.fpAccessTrap el) :=
        hS s _ hsc
      have route : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨
          (el = EL3 ∧ haveEL s.regs EL3 = true) := by
        rcases q with h | h | h
        · rcases h with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · obtain ⟨h1, h2⟩ := h
          exact .inr (.inr ⟨h1, el3Avail user.noAArch32Above ((Bool.and_eq_true _ _).mp h2).1⟩)
        · exact h.elim
      obtain ⟨next, mid, ⟨rec, el', casesEl, hpa, hNext⟩, fr, lead⟩ :=
        IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff el s user.noAArch32Above user.aa64el0
          user.aarch64
      have pos : el' = EL1 ∨ (el' = EL2 ∧ SimdAccess.el2At mid.regs = true) ∨ el' = EL3 := by
        rw [fr.1]
        rcases casesEl with ⟨rfl, h, _⟩ | ⟨rfl, _⟩
        · exact .inr (.inl ⟨rfl, h⟩)
        · rcases route with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr h.1)
      have no3 : el' = EL3 → haveEL s.regs EL3 = true := by
        intro h3
        rcases casesEl with ⟨rfl, _, _⟩ | ⟨rfl, _⟩
        · cases h3
        · rcases route with h | h | h
          · rw [h] at h3; cases h3
          · rw [h.1] at h3; cases h3
          · exact h.2
      have kind : EntryLivenessKindExt rec.exceptype := by
        refine .inl (.inl ?_)
        rcases casesEl with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [h, EntryReportKind]
      obtain ⟨u, hu, hel⟩ := entryTakenAt step frame (fr.1.trans same) pos no3 kind hpa
      have run : AArch64_AdvSIMDFPAccessTrap el s =
          .error (.User (.Error_ExceptionTaken ())) u := by
        rw [lead, hNext, ← hu, fr.1]
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_AdvSIMDFPAccessTrap el s = _ at h
        rw [run] at h; cases h
      · change AArch64_AdvSIMDFPAccessTrap el s = _ at h
        rw [run] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `takeException el rec ret off` (a direct entry call): the call-site scope gives the census's
`PartTakenQ` (target EL1, or EL2 with EL2 enabled, or an EL3 trap with EL3 implemented; a live entry
kind; `pavalid = false`). -/
theorem excCallOk_takeException (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s)
    (hS : ∀ {α : Type} (s : State) (c : Call α), S s c → PartTakenQ s c) :
    IsaWitness.Std.Cycle.ExcCallOk S P .takeException := by
  intro α c hk s hsc hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | takeException el rec ret off =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      have q : ExcCallPremise s (.takeException el rec ret off) ∨
          EL3TrapCallR s (.takeException el rec ret off) := hS s _ hsc
      have facts : (el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3) ∧
          (el = EL3 → haveEL s.regs EL3 = true) ∧
          EntryLivenessKindExt rec.exceptype ∧ rec.pavalid = false := by
        rcases q with ⟨r, k, pa, _⟩ | ⟨h1, h2, k, pa, _⟩ | ⟨h1, h2, k, pa, _⟩
        · refine ⟨?_, fun h3 => ?_, k, pa⟩
          · rcases r with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · rcases r with h | h
            · rw [h] at h3; cases h3
            · rw [h.1] at h3; cases h3
        · refine ⟨.inr (.inr h1), fun _ => ?_, k, pa⟩
          rcases h2 with h | h
          · exact el3Avail user.noAArch32Above ((Bool.and_eq_true _ _).mp h).1
          · exact ((Bool.and_eq_true _ _).mp h).1
        · refine ⟨.inr (.inr h1), fun _ => ?_, k, pa⟩
          rcases h2 with h | h
          · exact el3Avail user.noAArch32Above h.2.1
          · exact el3Avail user.noAArch32Above h.2.1
      obtain ⟨pos, el3, kind, pa⟩ := facts
      obtain ⟨u, hu, hel⟩ := entryTakenGen (ret := ret) (off := off) step frame el3 pos kind pa
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_TakeException el rec ret off s = _ at h
        rw [hu] at h; cases h
      · change AArch64_TakeException el rec ret off s = _ at h
        rw [hu] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk


/-- The routed target of an argument-free entry (EL1, or EL2 when EL2 is enabled) is never EL3. -/
theorem notEl3 {el : BitVec 2} (h : el = EL1 ∨ el = EL2) {s : State} :
    el = EL3 → haveEL s.regs EL3 = true := by
  intro h3; rcases h with h | h <;> rw [h] at h3 <;> cases h3

/-- `softwareBreakpoint imm` (BRK): an entry to EL1, or EL2 when EL2 is enabled with TGE or
MDCR_EL2.TDE; for any scope. -/
theorem excCallOk_swBrk (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s) : IsaWitness.Std.Cycle.ExcCallOk S P .softwareBreakpoint := by
  intro α c hk s _ hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | softwareBreakpoint imm =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      obtain ⟨next, entry, ⟨rec, hty, hpa, hNext⟩, fr, lead⟩ :=
        IsaWitness.ModelIface.Step.S3CallSub.swBrk_handoff imm s user.el0 user.noAArch32Above
          user.aa64el0
      let tg := if (SimdAccess.el2At s.regs && (SimdAccess.hcrTge s.regs ||
        ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs)) == 1#1))) = true then EL2 else EL1
      have lv : tg = EL1 ∨ (tg = EL2 ∧ SimdAccess.el2At s.regs = true) := by
        by_cases h : (SimdAccess.el2At s.regs && (SimdAccess.hcrTge s.regs ||
            ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs)) == 1#1))) = true
        · have e2 : tg = EL2 := by simp only [tg, h, ite_true]
          exact .inr ⟨e2, ((Bool.and_eq_true _ _).mp h).1⟩
        · have e1 : tg = EL1 := by simp only [tg, h]; rfl
          exact .inl e1
      have pos : tg = EL1 ∨ (tg = EL2 ∧ SimdAccess.el2At entry.regs = true) ∨ tg = EL3 := by
        rw [fr.1]; rcases lv with h | h
        · exact .inl h
        · exact .inr (.inl h)
      have no3 : tg = EL3 → haveEL s.regs EL3 = true :=
        notEl3 (by rcases lv with h | h; exact .inl h; exact .inr h.1)
      obtain ⟨u, hu, hel⟩ := entryTakenAt step frame (fr.1.trans same) pos no3
        (.inl (.inl (by simp [hty, EntryReportKind]))) hpa
      have run : AArch64_SoftwareBreakpoint imm s =
          .error (.User (.Error_ExceptionTaken ())) u := by
        rw [lead, hNext, ← hu, fr.1]
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_SoftwareBreakpoint imm s = _ at h
        rw [run] at h; cases h
      · change AArch64_SoftwareBreakpoint imm s = _ at h
        rw [run] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `checkSupervisorTrap imm` (the SVC trap check): either no trap (returns with the registers
unchanged), or an entry to EL2 with EL2 enabled; for any scope. -/
theorem excCallOk_svcTrap (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s) : IsaWitness.Std.Cycle.ExcCallOk S P .checkSupervisorTrap := by
  intro α c hk s _ hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | checkSupervisorTrap imm =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      obtain ⟨next, mid, hOut, hSame, hRun⟩ :=
        IsaWitness.Std.UserView.Decode.svcTrap_handoff imm s step.2
      rw [IsaWitness.Std.UserView.Decode.trapOutcome_iff] at hOut
      rcases hOut with rfl | ⟨hE2En, rec, hty, hpa, rfl⟩
      · have run : AArch64_CheckForSVCTrap imm s = .ok () mid := by rw [hRun]; rfl
        refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
        · change AArch64_CheckForSVCTrap imm s = _ at h
          rw [run] at h; cases h
          intro l _
          rw [hSame.1]; exact IsaWitness.Std.SummaryPhase0.agree_refl
        · change AArch64_CheckForSVCTrap imm s = _ at h
          rw [run] at h; cases h
      · have e2 : SimdAccess.el2At s.regs = true := by
          rw [IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0] at hE2En
          exact hE2En
        have pos : EL2 = EL1 ∨ (EL2 = EL2 ∧ SimdAccess.el2At mid.regs = true) ∨ EL2 = EL3 := by
          rw [hSame.1]; exact .inr (.inl ⟨rfl, e2⟩)
        obtain ⟨u, hu, hel⟩ := entryTakenAt (el := EL2) (rec := rec) step frame
          (hSame.1.trans same) pos (fun h => by cases h)
          (.inl (.inl (by simp [hty, EntryReportKind]))) hpa
        have pc : mid.regs._PC = s.regs._PC := by rw [hSame.1]
        have run : AArch64_CheckForSVCTrap imm s =
            .error (.User (.Error_ExceptionTaken ())) u := by
          rw [hRun]
          show EStateM.bind (AArch64_TakeException EL2 rec s.regs._PC 0) _ mid = _
          unfold EStateM.bind; rw [← pc, hu]
        refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
        · change AArch64_CheckForSVCTrap imm s = _ at h
          rw [run] at h; cases h
        · change AArch64_CheckForSVCTrap imm s = _ at h
          rw [run] at h; cases h
          exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `systemAccessTrap el ec`: the call-site scope gives the census's `PartTakenQ` (EC 0/7/24 to EL1,
or EL2 with EL2 enabled; or the EL3 FP trap, EC 7, with EL3 implemented). -/
theorem excCallOk_sysTrap (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s)
    (hS : ∀ {α : Type} (s : State) (c : Call α), S s c → PartTakenQ s c) :
    IsaWitness.Std.Cycle.ExcCallOk S P .systemAccessTrap := by
  intro α c hk s hsc hs
  haveI := stepSupplier
  obtain ⟨step, frame⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | systemAccessTrap el ec =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      have q : ExcCallPremise s (.systemAccessTrap el ec) ∨
          EL3TrapCallR s (.systemAccessTrap el ec) := hS s _ hsc
      have facts : (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧
          (el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨
            (el = EL3 ∧ haveEL s.regs EL3 = true)) := by
        rcases q with ⟨hec, r⟩ | h | ⟨h1, h2, h3⟩
        · refine ⟨hec, ?_⟩
          rcases r with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact h.elim
        · refine ⟨.inr (.inl h2), .inr (.inr ⟨h1, el3Avail user.noAArch32Above ?_⟩)⟩
          unfold IsaWitness.Std.SysTable.fpTrap3 at h3
          exact ((Bool.and_eq_true _ _).mp h3).1
      obtain ⟨hec, route⟩ := facts
      have upper : el ≠ EL0 := by rcases route with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have avail : haveEL s.regs el = true := by
        rcases route with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · rfl
        · exact availableEL2 h
        · exact h
      obtain ⟨next, mid, ⟨rec, hty, hpa, hNext⟩, fr, lead⟩ :=
        IsaWitness.ModelIface.Step.S3CallSub.sysTrap0724_handoff el ec s user.el0 upper avail
          user.aarch64 user.aa64el0 hec
      have pos : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At mid.regs = true) ∨ el = EL3 := by
        rw [fr.1]; rcases route with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h.1)
      have no3 : el = EL3 → haveEL s.regs EL3 = true := by
        intro h3; rw [← h3]; exact avail
      have kind : EntryLivenessKindExt rec.exceptype := by
        refine .inl (.inl ?_)
        rcases hty with h | h | h <;> simp [h, EntryReportKind]
      obtain ⟨u, hu, hel⟩ := entryTakenAt step frame (fr.1.trans same) pos no3 kind hpa
      have run : AArch64_SystemAccessTrap el ec s =
          .error (.User (.Error_ExceptionTaken ())) u := by
        rw [lead, hNext, ← hu, fr.1]
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_SystemAccessTrap el ec s = _ at h
        rw [run] at h; cases h
      · change AArch64_SystemAccessTrap el ec s = _ at h
        rw [run] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `callSupervisor imm` (SVC): an entry to EL1, or EL2 when EL2 is enabled with TGE, returning to
`PC + 4`; for any scope, at a call site that is also Non-secure (`NonSecureCycle`, from S3's
`CycleExecReady`). -/
theorem excCallOk_svc (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s ∧ NonSecureCycle s.regs) :
    IsaWitness.Std.Cycle.ExcCallOk S P .callSupervisor := by
  intro α c hk s _ hs
  haveI := stepSupplier
  obtain ⟨⟨step, frame⟩, ns⟩ := hP s hs
  cases c with
  | exc e =>
    cases e with
    | callSupervisor imm =>
      have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs :=
        (seeSetGet s.regs).symm
      have user := (userAtSee step same).1
      obtain ⟨next, entry, ⟨rec, hty, hpa, hNext⟩, fr, lead⟩ :=
        IsaWitness.Std.UserView.Decode.svc_handoff_with_record imm s step.2
          ((IsaWitness.Std.UserView.StepInt.thisInstrA64_iff).2
            (show s.regs.«__ThisInstrEnc» = .__A64 from frame.2)) ns step.1.mdscr.1
      let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
      have levels : target = EL1 ∨ target = EL2 := by
        unfold target; rw [undefTarget_eq]; split <;> simp
      have hEl2 : target = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
      have pos : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At s.regs = true) ∨
          target = EL3 := by
        rcases levels with h | h
        · exact .inl h
        · rw [IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0] at hEl2
          exact .inr (.inl ⟨h, hEl2 h⟩)
      have pos' : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At entry.regs = true) ∨
          target = EL3 := by rw [fr.1]; exact pos
      obtain ⟨u, hu, hel⟩ := entryTakenAtRet (ret := s.regs._PC + 4) (off := 0) (rec := rec)
        step frame (fr.1.trans same) pos' (notEl3 levels)
        (.inl (.inl (by simp [hty, EntryReportKind]))) hpa
      have run : AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) u := by
        rw [lead, hNext, hu]
      refine ⟨fun v s' h => ?_, fun e s' h => ?_⟩
      · change AArch64_CallSupervisor imm s = _ at h
        rw [run] at h; cases h
      · change AArch64_CallSupervisor imm s = _ at h
        rw [run] at h; cases h
        exact ⟨fun _ => .inl hel, fun x hx => by cases hx; rfl⟩
    | _ => cases hk
  | mem m => cases m <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- FEAT_GCS is not implemented at an `ExcCtx` call site (`ExecFrame`'s synchronous entry
configuration; the same field S3 uses, `gcsPushAt_false_of_execInvW'`). -/
theorem gcsOff {s : State} (h : ExcCtx s) : featureAt s.regs .FEAT_GCS = false :=
  h.2.1.1.2.2.2.2.2.2.2.1

/-- With FEAT_GCS not implemented, the GCS push/pop guard is off (a local copy of
`IsaWitness.Forms.TwoRun.gcsPushAt_off`, which a Release module may not import). -/
theorem gcsPushAtOff {r : Regs} (h : featureAt r .FEAT_GCS = false) :
    IsaWitness.Std.Forms.Branch.gcsPushAt r = false := by
  simp [IsaWitness.Std.Forms.Branch.gcsPushAt, IsaWitness.Std.Forms.Branch.gcsSelected, h]

/-- `gcsPop` (RET's guarded-control-stack pop): unreachable under a call-site scope giving
`PartTakenQ` (`gcsPushAt = true`) at an `ExcCtx` state (FEAT_GCS off), so `ws = []`. -/
theorem callOk_gcsPop (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s)
    (hS : ∀ {α : Type} (s : State) (c : Call α), S s c → PartTakenQ s c) :
    IsaWitness.Std.Cycle.CallOkUnder S P .gcsPop [] := by
  intro α c hk s hsc hs
  have off := gcsPushAtOff (gcsOff (hP s hs))
  cases c with
  | mem m =>
    cases m with
    | gcsPop v kind =>
      have on : IsaWitness.Std.Forms.Branch.gcsPushAt s.regs = true := hS s _ hsc
      exact absurd (off.symm.trans on) (by decide)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

/-- `gcsPush` (BL's guarded-control-stack push): unreachable as `callOk_gcsPop`. -/
theorem callOk_gcsPush (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (hP : ∀ s, P s → ExcCtx s)
    (hS : ∀ {α : Type} (s : State) (c : Call α), S s c → PartTakenQ s c) :
    IsaWitness.Std.Cycle.CallOkUnder S P .gcsPush [] := by
  intro α c hk s hsc hs
  have off := gcsPushAtOff (gcsOff (hP s hs))
  cases c with
  | mem m =>
    cases m with
    | gcsPush v =>
      have on : IsaWitness.Std.Forms.Branch.gcsPushAt s.regs = true := hS s _ hsc
      exact absurd (off.symm.trans on) (by decide)
    | _ => cases hk
  | exc e => cases e <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

end CertiFFI.Card.Rules.Release.Export.ExcCallOk
