/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Fault
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Chip.Interface.SveV1.V.Fault
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Register
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

open IsaWitness.Std.SveV1 (registerGate)
public section
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] stepSupplier
variable {real : Type} [SailReal real] {s f x z : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem siteFault (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    SiteFault k w x z := by
  have hit := maskOfSelection (IsaWitness.Std.SveV1.Libc.selectedAt site.selected)
  rcases site.cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, a, rfl, baseReg⟩ | ⟨rfl, a, rfl, baseReg, width⟩
  · exact .inl ⟨rfl, (registerGate (k := .cntb) H matched reach trivial hit bad).1⟩
  · exact .inr (.inl ⟨rfl, (registerGate (k := .whilelo) H matched reach trivial hit bad).1⟩)
  · refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    rcases (loadSitePath (real := real) a baseReg H matched reach).2 z bad with
      ⟨gate, _⟩ | ⟨u, rest⟩
    · exact .inl gate
    · exact .inr ⟨a, u, rfl, rest⟩
  · refine .inr (.inr (.inr ⟨rfl, ?_⟩))
    rcases (storeSitePath (real := real) a baseReg width H matched reach).2 z bad with
      ⟨gate, _⟩ | ⟨u, rest⟩
    · exact .inl gate
    · exact .inr ⟨a, u, rfl, width, baseReg, rest⟩

theorem siteTrap (h : SiteFault k w x z) :
    let entry := Register.SEE.set k.desc.see x.regs
    SveGateReceipt entry z ∨ ∃ va a, SveAbortTrace va a entry z := by
  rcases h with ⟨_, gate⟩ | ⟨_, gate⟩ | ⟨_, gate | ⟨a, u, _, hr, _, _, _, fault⟩⟩ |
    ⟨_, gate | ⟨a, u, _, _, _, hr, _, _, _, fault⟩⟩
  all_goals try exact .inl gate
  · have trace := byteFaultEntry (.inl ⟨a, fault⟩)
    rw [hr] at trace
    exact .inr trace
  · have trace := byteFaultEntry (.inr ⟨a, fault⟩)
    rw [hr] at trace
    exact .inr trace

end CertiFFI.Card.Rules.Std.SveV1
