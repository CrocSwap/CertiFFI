/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Address
public import IsaWitness.Release.Export.SveChangedFar
public import IsaWitness.Release.Export.UserSveFar
open IsaWitness.Std.SveV1 (changedFar)
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace CertiFFI.Card.Rules.Release.Observed.Address
open IsaWitness.Release.Observed.Address
set_option autoImplicit false
public section

theorem ofExact {selected reported : BitVec 64} (eq : reported = selected) (mode : Mode) :
    matchesFar mode selected reported := by
  subst reported
  cases mode <;> simp [matchesFar]

theorem regressions : matchesFar .invalid 0x1000 0xffff ∧
    matchesFar (.granule 12) 0x1000 0x1fff ∧ ¬ matchesFar .exactByte 0x1000 0x1fff ∧
    ¬ matchesFar (.granule 12) 0x1000 0x2000 := by
  unfold matchesFar
  decide +kernel

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [da : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
  {va : BitVec 64} {fault : FaultRecord} {u s z final : State}

theorem first (mode : Mode) (ready : CycleExecReady u) (mt : MatchesChipFull gb10 u.regs)
    (regs : s.regs = u.regs) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (bad : AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) z) :
    matchesFar mode va (z.regs.bank_BitVec_64 (Exception.farOf z.regs.PSTATE.EL)) ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = u.regs ∧
      rec.exceptype = .Exception_DataAbort ∧ rec.vaddress = va ∧
      AArch64_TakeException z.regs.PSTATE.EL rec u.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec u.regs._PC 0 before z := by
  obtain ⟨eq,h⟩ := abortFar ready mt regs shape data bad
  exact ⟨ofExact eq mode,h⟩

theorem row1124 (mode : Mode) (ready : CycleExecReady u) (mt : MatchesChipFull gb10 u.regs)
    (regs : s.regs = u.regs) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (bad : AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) z)
    (idle : Register.SPESampleInFlight.get z.regs = false) (done : userEnd z = .ok () final) :
    matchesFar mode va (final.regs.bank_BitVec_64 (Exception.farOf final.regs.PSTATE.EL)) := by
  exact ofExact (abortEndFar ready mt regs shape data bad idle done) mode

end

theorem row1136 (mode : Mode) {real : Type} [SailReal real] {s f x z : State} {w : BitVec 32}
    {k : DeltaKey} {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (changed : z.mem ≠ x.mem) :
    ex = .Error_ExceptionTaken () ∧
    ∃ (va : BitVec 64) (a : AccessDescriptor), a.acctype = .AccessType_SVE ∧
      SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z ∧
      matchesFar mode va (z.regs.bank_BitVec_64 (Exception.farOf z.regs.PSTATE.EL)) ∧
      ∀ final, userEnd z = .ok () final →
        matchesFar mode va (final.regs.bank_BitVec_64 (Exception.farOf final.regs.PSTATE.EL)) := by
  obtain ⟨taken,va,a,active,tr,eq,done⟩ := changedFar H matched reach hit bad changed
  exact ⟨taken,va,a,active,tr,ofExact eq mode,fun endState he => ofExact (done endState he) mode⟩

end
end CertiFFI.Card.Rules.Release.Observed.Address
