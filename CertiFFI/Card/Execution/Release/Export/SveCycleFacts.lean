/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Execution.Release.Export.SveLoadDecode
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCycle
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FinishControl
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishControl

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.SimdLength
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000

attribute [local instance] stepSupplier

private theorem storeControlResult (w : BitVec 32) (imm : Bool) :
    (imm = false → (w.extractLsb' 16 5).toNat ≠ 31) →
      ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u → ExecInvW [] u u →
      let result := (storeFinish w imm (lengthAt u.regs).toNat).run u
      (∃ z, result = .ok () z ∧ CycleExecReady z ∧
        z.regs._PC = u.regs._PC ∧ z.regs.__BranchTaken = u.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc) ∨
        (∃ z va acc, result = .error (.User (.Error_ExceptionTaken ())) z ∧
          acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc u.regs z) ∨
        ∃ v, v.regs = u.regs ∧ result = AArch64_SPAlignmentFault () v := by
    intro valid u backed data state
    rcases storeFinishControlKind w imm valid backed state data with
      ⟨z, normal, frame, regs⟩ | ⟨z, va, acc, bad, kind, trace, _⟩ | ⟨v, eq, sp⟩
    · exact .inl ⟨z, normal, frame.1.1.1, by rw [regs]; exact ⟨rfl, rfl, rfl⟩⟩
    · exact .inr (.inl ⟨z, va, acc, bad, kind, trace⟩)
    · exact .inr (.inr ⟨v, congrArg (·.regs) eq, sp⟩)

private theorem loadControlResult (w : BitVec 32) (imm : Bool) :
    ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u → ExecInvW [] u u →
      let result := (loadFinish w imm (lengthAt u.regs).toNat).run u
      (∃ z, result = .ok () z ∧ CycleExecReady z ∧
        z.regs._PC = u.regs._PC ∧ z.regs.__BranchTaken = u.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc) ∨
        (∃ z va acc, result = .error (.User (.Error_ExceptionTaken ())) z ∧
          acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc u.regs z) ∨
        ∃ v, v.regs = u.regs ∧ result = AArch64_SPAlignmentFault () v := by

    intro u backed data state
    rcases loadFinishControl w imm backed state data with
      ⟨z, m, v, normal, frame, same, regs, _, _⟩ |
      ⟨z, va, acc, bad, kind, trace, _⟩ | ⟨v, eq, _, sp⟩
    · have phase : CycleExecReady u :=
        IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.symm frame.1.1.1
      exact .inl ⟨z, normal, loadedPhase phase regs, by rw [regs]; exact ⟨rfl, rfl, rfl⟩⟩
    · exact .inr (.inl ⟨z, va, acc, bad, kind, trace⟩)
    · exact .inr (.inr ⟨v, congrArg (·.regs) eq, sp⟩)

theorem byteAtStart {real : Type} [SailReal real] {x : State}
    {w : BitVec 32} {k : DeltaKey} (reg : ¬RegisterKey k)
    (chip : MatchesChipFull gb10 x.regs) (ram : DataMemoryBacked x)
    (memory : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready k x) (hit : w &&& k.desc.mask = k.desc.value) :
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    RegisterRelease x k.desc.see decode ∧
      ∀ z, decode x = .ok () z →
        z.regs._PC = x.regs._PC ∧ z.regs.__BranchTaken = x.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = x.regs.__ThisInstrEnc := by
  cases k <;> try exact False.elim (reg trivial)
  case st1bBi =>
    exact storeDecode (imm := true) chip ram memory inv ready hit (storeControlResult w true)
  case st1bBr =>
    exact storeDecode (imm := false) chip ram memory inv ready hit (storeControlResult w false)
  case ld1bBi =>
    exact loadDecode (imm := true) chip ram memory inv ready hit (loadControlResult w true)
  case ld1bBr =>
    exact loadDecode (imm := false) chip ram memory inv ready hit (loadControlResult w false)

theorem selectedAtReach {real : Type} [SailReal real]
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {k : DeltaKey}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value) :
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    RegisterRelease x k.desc.see decode ∧
      ∀ z, decode x = .ok () z →
        z.regs._PC = x.regs._PC ∧ z.regs.__BranchTaken = x.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = x.regs.__ThisInstrEnc := by
  obtain ⟨chip, enc⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1 k
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase, ram, memory, inv⟩ := sveFetchFrame H reach mem
  by_cases reg : RegisterKey k
  · exact ⟨(registerAtReach H matched reach reg hit).toRegisterRelease,
      fun _ ran => registerControls reg hit ready phase enc chip ran⟩
  exact byteAtStart reg chip ram memory inv ready hit

theorem sveCycleFacts : CycleFacts (inventory bytePrograms) := by
  intro real inst s c acc w H matched aligned view k hit
  apply selectedCycle H matched aligned view hit
  intro f x drawn reach
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  have post := (selectedAtReach (real := real) H matched reach hit).1
  obtain ⟨t, kept, result, _⟩ := releaseSuffix drawn phase cfg post
  exact ⟨t, kept, result⟩

/-- An active row at an arbitrary decode floor. Byte memory hypotheses are
needed only on the four byte rows. This version does not assume a fetch. -/
theorem activeRelease {real : Type} [SailReal real] {s : State}
    {k : DeltaKey} {floor : Option Int} {w : BitVec 32}
    (adm : active w floor k = true) (ready : Ready k s)
    (byte : ¬ RegisterKey k →
      DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ ExecInvW [] s s)
    (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    select w floor = some (.extra k) ∧
      SelectedRelease k floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨hit, rank⟩ := activeHit adm
  have sel := selectIff.mpr ⟨hit, rank⟩
  refine ⟨sel, ?_, hit, rank, selectedWord sel ready⟩
  by_cases reg : RegisterKey k
  · cases k <;> try contradiction
    case cntb => exact cntbHitRelease w s hit ready phase enc matched
    case dup => exact dupHitRelease w s hit ready phase enc matched
    case ptrue => exact ptrueHitRelease w s hit ready phase enc matched
    case whilelo => exact whileloHitRelease w s hit ready phase enc matched
  obtain ⟨ram, mem, inv⟩ := byte reg
  exact (byteAtStart reg matched ram mem inv ready hit).1

end CertiFFI.Card.Execution.Std.SveV1
