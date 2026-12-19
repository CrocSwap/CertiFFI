/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSveSee
import IsaWitness.ModelIface.Step.Export.S3Undef
public import CertiFFI.Card.Execution.Release.Export.SveSelectedOutcome
public import CertiFFI.Card.Execution.Release.Export.SveTop
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Release.Export.SveV1.B
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.ModelIface.Step.Export.HalfA4
public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

variable {f x z : State} {drawn : __InstrEnc × BitVec 32}

theorem selectedHandler (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    z.regs = Register.SEE.set k.desc.see x.regs ∧
      CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs := by
  have post := (selectedAtReach (real := real) H matched reach hit).1
  cases post.terminal with
  | normal _ ran _ => rw [ran] at bad; cases bad
  | taken _ ran _ _ => rw [ran] at bad; cases bad; cases kind
  | undef _ ran same =>
    rw [ran] at bad
    cases bad
    have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    exact ⟨same, seeControls (sveFetchFrame H reach mem).2.2.2 same⟩

theorem selectedUndefined (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ EL0 ∧ (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
    t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = z.regs ∧
      rec.exceptype = .Exception_Uncategorized ∧
      Iesb.Receipt Iesb.entrySub t.regs.PSTATE.EL rec s.regs._PC 0 before t := by
  obtain ⟨same, cfg, _⟩ := selectedHandler H matched reach hit bad rfl
  have pc : z.regs._PC = s.regs._PC := by rw [same]; exact (reachedPc H reach).1
  have post := (selectedAtReach (real := real) H matched reach hit).1
  cases post.outcome with
  | normal _ ran _ | taken _ ran _ => rw [ran] at bad; cases bad
  | undef _ ran live =>
    rw [bad] at ran
    cases ran
    obtain ⟨y, eq, _, levels, before, rec, regs, cls, receipt⟩ :=
      finishUndefined live cfg drawn.1 drawn.2
    rw [entry] at eq
    cases eq
    rw [pc] at receipt
    refine ⟨?_, levels, ?_, before, rec, regs, cls, receipt⟩
    · rcases levels with one | two <;> intro h <;> first
      | rw [one] at h; cases h
      | rw [two] at h; cases h
    · obtain ⟨_, _, _, saved, _⟩ := receipt
      exact saved

end CertiFFI.Card.Execution.Std.SveV1
