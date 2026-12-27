/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveBytePath
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.TerminalDecode
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
import IsaWitness.ModelIface.Step.Export.SveV1.V.Trap
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Handoff
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.BeforeEntry
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Core.Export.ModelFacts

open IsaWitness.Release.Export.Faults (availableEL2)
public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1
open CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.S3CallSub
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000


attribute [local instance] stepSupplier

private theorem trapExit {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    (user0 : Debug.UserCtx s) (halt0 : haltedAt s.regs = false) (quiet0 : CatchQuiet s)
    (frame0 : ExecFrame s.regs) (el3 : haveEL s.regs EL3 = true)
    (same : t.regs = s.regs) (pos : SupportsEl t el)
    (kind : EntryLivenessKindExt rec.exceptype) (pa : rec.pavalid = false) :
    TerminalExit s 0 (AArch64_TakeException el rec t.regs._PC 0 t) := by
  have user : Debug.UserCtx t := by
    rcases user0 with ⟨a, b, c, d, e, f⟩
    exact ⟨same ▸ a, same ▸ b, same ▸ c, same ▸ d, same ▸ e, same ▸ f⟩
  have halt : haltedAt t.regs = false := by rw [same]; exact halt0
  have quiet : CatchQuiet t := by unfold CatchQuiet; rw [same]; exact quiet0
  have cfg : ExecFrame t.regs := by rw [same]; exact frame0
  have nz : el ≠ EL0 := by rcases pos with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL t.regs el = true := by
    rcases pos with rfl | ⟨rfl, h⟩ | rfl
    · rfl
    · exact availableEL2 h
    · rw [same]; exact el3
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
  refine .taken u ran ?_ ?_
  · intro start
    have valid : BttNotReset t.regs := by rw [same]; exact start
    have kept := Decode.takeException_btt_a64 el rec t.regs._PC 0 t valid user.aarch64 valid
    rw [ran] at kept
    exact kept
  · have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec _ _ t ctx quiet).2 _ _ ran).2
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    have level : u.regs.PSTATE.EL = el := by
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    rw [level]; exact nz


theorem checkTerminal (p : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ t, (NoME p.run t ∧ Decode.NoSee (p.run t)) ∧ KeepsBtt p.run t) :
    (NoME (checkSVE p).run s ∧ Decode.NoSee ((checkSVE p).run s)) ∧
      KeepsBtt (checkSVE p).run s := by
  have frame := executionFrame cfg encoding matched
  have el3 := gb10EL3 matched
  cases accessPath p s matched with
  | normal t same eq =>
    obtain ⟨⟨clean, noSee⟩, preserve⟩ := normal t
    unfold NoME KeepsBtt at *
    rw [eq]
    exact ⟨⟨clean, noSee⟩, fun h => preserve (by rw [same]; exact h)⟩
  | undef t same eq =>
    unfold NoME KeepsBtt
    rw [eq]
    exact ⟨⟨rfl, rfl⟩, fun h => show BttNotReset t.regs from by rw [same]; exact h⟩
  | vector t same el pos eq =>
    obtain ⟨v, level, rec, hv, support, kind, pa, run⟩ := vectorEntry t el pos
    apply TerminalExit.release (idx := 0)
    rw [eq, run]
    exact trapExit user halted quiet frame el3 (hv.trans same) support (.inr (.inl kind)) pa
  | fp t same el pos eq =>
    have usr : Debug.UserCtx t := by
      rcases user with ⟨a, b, c, d, e, f⟩
      exact ⟨same ▸ a, same ▸ b, same ▸ c, same ▸ d, same ▸ e, same ▸ f⟩
    obtain ⟨_, mid, ⟨rec, target, route, pa, run⟩, take, lead⟩ :=
      fpTrap_handoff el t usr.noAArch32Above usr.aa64el0 usr.aarch64
    apply TerminalExit.release (idx := 0)
    rw [eq, fpEntry, lead, run]
    have pc : t.regs._PC = mid.regs._PC := by rw [take.1]
    rw [pc]
    refine trapExit user halted quiet frame el3 (take.1.trans same) ?_ (.inl (.inl ?_)) pa
    · unfold SupportsEl
      rw [take.1]
      rcases route with ⟨rfl, en, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inl ⟨rfl, en⟩)
      · exact pos
    · rcases route with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [h, EntryReportKind]

end CertiFFI.Card.Execution.Std.SveV1
