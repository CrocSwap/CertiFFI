/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveChangeByte
public import CertiFFI.Card.Execution.Release.Export.SveSiteReturn
public import IsaWitness.Release.Export.UserSveFar
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Fault
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 22000
attribute [local instance] stepSupplier

theorem changedFar {real : Type} [SailReal real] {s f x z : State} {w : BitVec 32}
    {k : DeltaKey} {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (changed : z.mem ≠ x.mem) :
    ex = .Error_ExceptionTaken () ∧
    ∃ (va : BitVec 64) (a : AccessDescriptor), a.acctype = .AccessType_SVE ∧
      SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z ∧
      z.regs.bank_BitVec_64 (Exception.farOf z.regs.PSTATE.EL) = va ∧
      ∀ final, userEnd z = .ok () final →
        final.regs.bank_BitVec_64 (Exception.farOf final.regs.PSTATE.EL) = va := by
  obtain ⟨rfl, _⟩ := Pattern.abortOfChange H matched reach hit bad changed
  have byte : ¬ RegisterKey k := by
    intro reg
    have mem := (reachedRegisterEvents (real := real) H matched reach k reg hit).2.1
    rw [bad] at mem
    exact changed mem
  obtain ⟨va, a, kind, trace⟩ := Pattern.changeByte H matched reach hit byte z bad changed
  refine ⟨rfl, va, a, kind, trace, ?_⟩
  obtain ⟨fault, v, _, _, _, _, regs, shape, access, abort, _⟩ := trace
  let u : State := {x with regs := Register.SEE.set k.desc.see x.regs}
  have phase : CycleExecReady u := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _
    (sveFetchFrame H reach (by cases H.tr <;> assumption)).1
  have mt : MatchesChipFull gb10 u.regs := (reachedMatch H matched reach).1
  have data : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [access, kind]; rfl
  have ep := takenReady H matched reach hit bad
  exact ⟨(abortFar phase mt regs shape data abort).1,
    fun _ done => abortEndFar phase mt regs shape data abort ep.1 done⟩

end CertiFFI.Card.Execution.Std.SveV1
