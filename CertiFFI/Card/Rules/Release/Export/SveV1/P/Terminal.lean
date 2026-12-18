/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Handoff
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.BeforeEntry
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1
open CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

inductive TerminalExit (s : State) (idx : Int)
    (result : EStateM.Result (Sail.Error exception) State Unit) : Prop
  | normal (t : State) (ran : result = .ok () t) (btt : BttNotReset s.regs → BttNotReset t.regs)
  | undef (t : State) (ran : result = .error (.User (.Error_Undefined ())) t)
      (same : t.regs = Register.SEE.set idx s.regs)
  | taken (t : State) (ran : result = .error (.User (.Error_ExceptionTaken ())) t)
      (btt : BttNotReset s.regs → BttNotReset t.regs) (upper : t.regs.PSTATE.EL ≠ EL0)

theorem entryTerminal {s : State} {idx : Int}
    {result : EStateM.Result (Sail.Error exception) State Unit}
    (step : Debug.Off s ∧ Debug.UserCtx s) (frame : ExecFrame s.regs)
    (el3 : haveEL s.regs EL3 = true)
    (path : EntryAtSee s idx result) : TerminalExit s idx result := by
  haveI := stepSupplier
  obtain ⟨t, el, rec, same, pos, kind, pa, eq⟩ := path
  obtain ⟨user, halt, quiet, btt⟩ := userAtSee step same
  have cfg : ExecFrame t.regs := by rw [same]; exact frame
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
  refine .taken u (eq.trans ran) ?_ ?_
  · intro start
    have valid := btt start
    have kept := Decode.takeException_btt_a64 el rec t.regs._PC 0 t valid user.aarch64 valid
    rw [ran] at kept
    exact kept
  · have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec _ _ t ctx quiet).2 _ _ ran).2
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    have level : u.regs.PSTATE.EL = el := by
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    rw [level]; exact nz

theorem beforeTerminal {s t : State} {idx : Int}
    {result : EStateM.Result (Sail.Error exception) State Unit}
    (step : Debug.Off s ∧ Debug.UserCtx s) (frame : ExecFrame s.regs)
    (el3 : haveEL s.regs EL3 = true)
    (see : t.regs = Register.SEE.set idx s.regs) (path : BeforeEntry t result) :
    TerminalExit s idx result := by
  haveI := stepSupplier
  cases path with
  | normal u ran bt =>
    refine .normal u ran ?_
    unfold BttNotReset
    rw [bt, see]
    exact fun h => h
  | undef u same ran => exact .undef u ran (same.trans see)
  | vector u same el pos ran =>
    obtain ⟨v, level, rec, hv, support, kind, pa, eq⟩ := vectorEntry u el pos
    exact entryTerminal step frame el3
      ⟨v, level, rec, hv.trans (same.trans see), support, .inr (.inl kind), pa, ran.trans eq⟩
  | fp u same el pos ran =>
    rw [ran, fpEntry]
    exact entryTerminal step frame el3 (fpHandoff el step (same.trans see) pos)
  | bti u same ran =>
    rw [ran]
    exact entryTerminal step frame el3 (btiHandoff _ step (same.trans see))

end CertiFFI.Card.Rules.Std.SveV1
