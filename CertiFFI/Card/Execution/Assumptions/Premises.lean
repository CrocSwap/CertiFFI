/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Chip.Interface.CycleData
public import OSWitness.Deploy.Maintained

@[expose] public noncomputable section

namespace CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- Premises fixed by the chip and EL3 firmware configuration. -/
structure ChipPremises (s : State) : Prop where
  aa64el0 : IsaWitness.Chip.CycleData.aa64el0 s
  noAArch32Above : IsaWitness.Chip.CycleData.noAArch32Above s
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  census : CensusReady s.regs
  intCfg : UserView.CycleInterruptEntryConfig s.regs
  nonSecure : UserView.NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : IsaWitness.Chip.CycleData.ls64Dep s
  noMteStoreOnly : IsaWitness.Chip.CycleData.noMteStoreOnly s
  mte4PAuth2 : IsaWitness.Chip.CycleData.mte4PAuth2 s
  el3SysTrapRes0 :
    (featureAt s.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1) ∧
    (featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1)

/-- Premises about the fetched instruction word and inventory (parameterized by `canon`). -/
structure WordPremises (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop where
  witnessed :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
          (inv f).isSome
  classified :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none
  noLdxpDefect :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  noImpDefSys :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ImpDefSysWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  esbCfg :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        EsbWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true →
          s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
            _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2
  ls64Out : featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  invCanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w

/-- Run-state premises at an EL0 cycle start. -/
structure RunPremises (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  seeClean : Register.SEE.get s.regs < 0
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

/-- L1 cycle-start premises grouped by supplier (D186, generic in `canon`). -/
structure L1CycleStartPremises (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises canon inv s c acc
  runState : RunPremises s c acc

/-- Word premises extended with `WordFetch357S`. -/
structure WordPremises357S (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop extends WordPremises canon inv s c acc where
  word357 : WordFetch357S s c acc

/-- L1 cycle-start premises, structural word version (D368, generic in `canon`). -/
structure L1CycleStartPremises357S (canon inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises357S canon inv s c acc
  runState : RunPremises s c acc

/-- [F] Lane L1 (`M2`) Release.Premises contract. -/
class UserPremisesFacts (canon : InventoryWitnesses) : Prop where
  readableLeaf_fetch_read : ∀ {s : State} {va : BitVec 64} (_ : ReadableLeaf s va)
    {b : BitVec 8}, el0FetchByte? s va = some b → el0ReadByte? s va = some b
  wordPremises_of_flat : ∀ {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {inv : InventoryWitnesses} (_ : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (_ : s.regs._PC.toNat % 4 = 0)
    (_ : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (_ : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (_ : ∃ k, classifyForm (flatWordAt f s.regs._PC) = some k ∧ (inv k).isSome)
    (_ : LdxpOverlap128Word (flatWordAt f s.regs._PC) = false)
    (_ : ImpDefSysWord (flatWordAt f s.regs._PC) = false)
    (_ : EsbWord (flatWordAt f s.regs._PC) = true →
      s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2)
    (_ : featureAt s.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (_ : ∀ k w, inv k = some w → canon k = some w)
    {P : BitVec 32 → Prop} (_ : P (flatWordAt f s.regs._PC)),
    WordPremises canon inv s c acc ∧
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)
  svc_no_retry : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → Boundary.cycleSvcWord s ≠ none →
    ¬ NoTargetRetryV2 real inv s t
  entryHostPC_of_cycle : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t → t.regs.PSTATE.EL ≠ 0#2 →
    EntryHostPC s t

end CertiFFI.Card.Execution.Assumptions
