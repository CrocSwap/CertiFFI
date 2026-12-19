/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetFootprint
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetStepInv
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0BrbeOff
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0SpeReads
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetStepInvF
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Card.Rules.Release.TwoRun.RetWordP
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF

/-!
# `IsaWitness.Release.Export.CT0RetCard`: the CT0 card's RET-word interface (D2122, G2 (B))

Real declarations of what the CT0 card's RET word (word 34) cites, under one card row (boss
07:24Z, option (B); the card gate attributes a constant to its declaring module, so `export`
aliases do not count). Every definition here is the internal one by `rfl`, so no copy can drift
(`retFp_eq`, `retFrame_iff`, `retStepInv_iff`, `brbeOffR_iff`, `speReads_eq`):

* `retFp`, `RetFrame`, `RetStepInv` (`Release.TwoRun.RetWord`), `BrbeOffR`
  (`ModelIface.Arch.BranchProfOff`), `speReads` (`UserView.SpeQuery`);
* `RetFrame`'s single-run facts: `RetFrame.{mem, off, user, btt, edesrZero, emulatorOff}`,
  `retFrame_{featureAt, implParams, census, profInv, quietPend, brbeOffR, pstate}`, the seven
  `retFrame_bank*` (a bank entry off `retFp` is kept) and `retFrame_viewKeep` (to
  `CT0AluCard.ViewKeep`);
* `RetStepInv.of_parts` and `retWord_spairP` (E-ret: the RET word's decode pairing at a public
  set `P`).

The model's class instances are resolved here (`SveV1Closed`, `SveV1.stepSupplier`), so no
statement has a class binder but `SailReal`/`SailReal.Laws`. Debt (reviewer-2): retire for
`export` aliases once the card gate reads aliases. Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView (StepReady)
set_option autoImplicit false

/-! ## Connections to the internal definitions -/

theorem retFp_eq : retFp = TwoRun.RetWord.retFp := rfl

theorem retFrame_iff {s t : State} : RetFrame s t ↔ TwoRun.RetWord.RetFrame s t := Iff.rfl

theorem retStepInv_iff {I : State → Prop} : RetStepInv I ↔ TwoRun.RetWord.RetStepInv I :=
  Iff.rfl

theorem brbeOffR_iff {r : Regs} :
    BrbeOffR r ↔ IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r := Iff.rfl

theorem speReads_eq : speReads = IsaWitness.Std.UserView.SpeQuery.speReads := rfl

/-! ## `RetFrame`'s single-run facts -/

section frame
variable {s t : State}

theorem RetFrame.mem (h : RetFrame s t) : t.mem = s.mem := CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetFrame.mem h
theorem RetFrame.off (h : RetFrame s t) : Debug.Off t := CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetFrame.off h
theorem RetFrame.user (h : RetFrame s t) : Debug.UserCtx t := CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetFrame.user h
theorem RetFrame.btt (h : RetFrame s t) : IsaWitness.Std.UserView.BttNotReset t.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetFrame.btt h
theorem RetFrame.edesrZero (h : RetFrame s t) : EdesrZero t.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetFrame.edesrZero h
theorem RetFrame.emulatorOff (h : RetFrame s t) : EmulatorTerminationOff t.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetFrame.emulatorOff h

theorem retFrame_featureAt (h : RetFrame s t) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_featureAt h f
theorem retFrame_implParams (h : RetFrame s t) :
    ImplementationParametersWellFormed t.regs ↔ ImplementationParametersWellFormed s.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_implParams h
theorem retFrame_census (h : RetFrame s t) : CensusReady t.regs ↔ CensusReady s.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_census h
theorem retFrame_profInv (h : RetFrame s t) :
    IsaWitness.Forms.TwoRun.ProfInv t.regs ↔ IsaWitness.Forms.TwoRun.ProfInv s.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_profInv h
theorem retFrame_quietPend (h : RetFrame s t) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_quietPend h
theorem retFrame_brbeOffR (h : RetFrame s t) : BrbeOffR t.regs ↔ BrbeOffR s.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_brbeOffR h
theorem retFrame_pstate (h : RetFrame s t) : t.regs.PSTATE = s.regs.PSTATE :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_pstate h

theorem retFrame_bank64 (h : RetFrame s t) (k : Bank_BitVec_64)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_64 k) = false) :
    t.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bank64 h k hk

theorem retFrame_bank32 (h : RetFrame s t) (k : Bank_BitVec_32)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_32 k) = false) :
    t.regs.bank_BitVec_32 k = s.regs.bank_BitVec_32 k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bank32 h k hk

theorem retFrame_bank128 (h : RetFrame s t) (k : Bank_BitVec_128)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_128 k) = false) :
    t.regs.bank_BitVec_128 k = s.regs.bank_BitVec_128 k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bank128 h k hk

theorem retFrame_bankVB32 (h : RetFrame s t) (k : Bank_Vector_Bool_32)
    (hk : ∀ w ∈ retFp, w.overlaps (.bVector_Bool_32 k) = false) :
    t.regs.bank_Vector_Bool_32 k = s.regs.bank_Vector_Bool_32 k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bankVB32 h k hk

theorem retFrame_bankIntId (h : RetFrame s t) (k : Bank_Option_InterruptID)
    (hk : ∀ w ∈ retFp, w.overlaps (.bOption_InterruptID k) = false) :
    t.regs.bank_Option_InterruptID k = s.regs.bank_Option_InterruptID k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bankIntId h k hk

theorem retFrame_bankSignal (h : RetFrame s t) (k : Bank_Signal)
    (hk : ∀ w ∈ retFp, w.overlaps (.bSignal k) = false) :
    t.regs.bank_Signal k = s.regs.bank_Signal k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bankSignal h k hk

theorem retFrame_bankBool (h : RetFrame s t) (k : Bank_Bool)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBool k) = false) :
    t.regs.bank_Bool k = s.regs.bank_Bool k :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_bankBool h k hk

/-- The EL0 views are kept by a RET step. -/
theorem retFrame_viewKeep (h : RetFrame s t) : CT0AluCard.ViewKeep s t :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  CT0AluCard.ViewKeep.ofInt (CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_viewKeep h)

end frame

/-! ## E-ret -/

/-- A RET closure record from its parts. -/
theorem RetStepInv.of_parts {I : State → Prop}
    (hkeep : ∀ s t, I s → RetFrame s t → I t)
    (off : ∀ s, I s → Debug.Off s) (user : ∀ s, I s → Debug.UserCtx s)
    (emu : ∀ s, I s → EmulatorTerminationOff s.regs) (edesr : ∀ s, I s → EdesrZero s.regs)
    (btt : ∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs)
    (prof : ∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs)
    (brbe : ∀ s, I s → BrbeOffR s.regs)
    (impl : ∀ s, I s → ImplementationParametersWellFormed s.regs)
    (census : ∀ s, I s → CensusReady s.regs) : RetStepInv I :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetStepInv.of_parts hkeep off user emu edesr btt prof brbe impl census

/-- **E-ret.** The RET word's decode pairing at a public set `P`, from the closure record and
`SEE = -1` at the start. -/
theorem retWord_spairP {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInv I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.retWord_spairP x hI hR hf hpc hvl hrn hbr hspe hpm hamb

/-! ## E-ret with BRBE absent (D2049 (2), option (b))

`RetBrbeF`: the RET pairing at `ProfInv ∧ SpeOffR ∧ FEAT_BRBE = false`. The model calls
`BRBEBranch` only when `HaveBRBExt ()` (`FEAT_BRBE`) holds, so the card needs no
`MDCR_EL3.SBRBE` fact. `FEAT_BRBE = false` is the chip premise `CycleInterruptEntryConfig`
(`EntryLivenessConfig`). -/

theorem retStepInvF_iff {I : State → Prop} :
    RetStepInvF I ↔ CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF.RetStepInvF I :=
  Iff.rfl

/-- A RET closure record (BRBE absent) from its parts. -/
theorem RetStepInvF.of_parts {I : State → Prop}
    (hkeep : ∀ s t, I s → RetFrame s t → I t)
    (off : ∀ s, I s → Debug.Off s) (user : ∀ s, I s → Debug.UserCtx s)
    (emu : ∀ s, I s → EmulatorTerminationOff s.regs) (edesr : ∀ s, I s → EdesrZero s.regs)
    (btt : ∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs)
    (prof : ∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs)
    (brbe : ∀ s, I s → featureAt s.regs .FEAT_BRBE = false)
    (impl : ∀ s, I s → ImplementationParametersWellFormed s.regs)
    (census : ∀ s, I s → CensusReady s.regs) : RetStepInvF I :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF.RetStepInvF.of_parts hkeep off user emu edesr btt prof brbe impl census

/-- **E-ret, BRBE absent.** The RET word's decode pairing at a public set `P`, from the record
with `FEAT_BRBE = false` and `SEE = -1` at the start. -/
theorem retWord_spairPF {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInvF I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF.retWord_spairPF x hI hR hf hpc hvl hrn hbr hspe hpm hamb

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
