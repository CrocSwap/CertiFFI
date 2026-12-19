/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Walk
public import IsaWitness.Cycle.Export.SveV1.R
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {x z : State} {k : DeltaKey} {floor : Option Int}
  {w : BitVec 32} {ex : exception}

theorem byteSelectedEntry (mem : ¬RegisterKey k) (act : active w floor k = true)
    (ready : Ready k x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (memory : Mem.Store.MemPremises x) (inv : ExecInvW [] x x) :
    select w floor = some (.extra k) ∧
    SelectedRelease k floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨hit, rank⟩ := activeHit act
  have sel := selectIff.mpr ⟨hit, rank⟩
  exact ⟨sel, (byteAtStart mem matched ram memory inv ready hit).1,
    hit, rank, selectedWord sel ready⟩

theorem byteDecodeError (mem : ¬RegisterKey k) (act : active w floor k = true)
    (ready : Ready k x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (memory : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (nt : IsExceptionTaken ex ≠ true) : ex = .Error_Undefined () := by
  have post := (byteSelectedEntry (real := real) mem act ready matched ram memory inv).2
  cases post.outcome with
  | normal _ eq _ => rw [run] at eq; cases eq
  | undef _ eq _ => rw [run] at eq; cases eq; rfl
  | taken _ eq _ => rw [run] at eq; cases eq; exact (nt rfl).elim

theorem byteHandler (mem : ¬RegisterKey k) (act : active w floor k = true)
    (ready : Ready k x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (memory : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs := by
  have post := (byteSelectedEntry (real := real) mem act ready matched ram memory inv).2
  cases post.terminal with
  | normal _ eq _ => rw [run] at eq; cases eq
  | taken _ eq _ _ => rw [run] at eq; cases eq; cases kind
  | undef _ eq same =>
    rw [run] at eq
    cases eq
    rw [same]
    exact ⟨inv.1.1.2.1.1, seeKernel _ _ inv.1.1.2.2.1⟩

end CertiFFI.Card.Execution.Std.SveV1
