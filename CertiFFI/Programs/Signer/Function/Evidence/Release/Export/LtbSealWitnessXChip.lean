module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessXChipPe
public import OSWitness.Chip.El0Profile
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessXStart
public import CertiFFI.Card.Bridge.Chip.Interface.Discharge
public import CertiFFI.Card.Bridge.Chip.Interface.GB10
/-!
# The measured-ID card-entry state on a Cortex-X925 core of GB10 (burn-3 pre-review D4)

`LtbSealWitnessX.stS` is `LtbSealWitnessM.stS` with MIDR_EL1 = profile.midrX925 (Cortex-X925 r0p1) and
REVIDR_EL1 = 0, GB10 PE 5's values. The X925 and A725 decided-feature tables (`GB10Data`, 217 and
216 rows) differ only at FEAT_RPRFM (X925: false; A725: undecided, and the witness's unmeasured
choice is false), so the same feature vector serves both core types. It carries GB10's EL0 ID
registers as measured on all 20 cores (`CTR_EL0 = profile.ctr`, `DCZID_EL0 = profile.dczid`, `CNTFRQ_EL0 =
profile.cntfrq`; OSWitness `docs/ledger-research/measure/m-idview.out`) and matches the GB10 profile on
PE 5, so it is on an X925 core of GB10 in OSWitness's pinned sense (`V1Cfg.gb10Chip F₀` at `F₀ :=
featureAt stS.regs`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessX
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem ctr : stS.regs.bank_BitVec_64 .CTR_EL0 = OSWitness.Generated.el0.ctr := by decide +kernel
theorem dczid : stS.regs.bank_BitVec_64 .DCZID_EL0 = OSWitness.Generated.el0.dczid := by decide +kernel
theorem cntfrq : stS.regs.bank_BitVec_64 .CNTFRQ_EL0 = OSWitness.Generated.el0.cntfrq := by decide +kernel

/-- Every feature X925 decides, the witness feature vector (PE 0's, unmeasured = false) agrees. -/
private theorem x925_feat (f : Feature) (v : Bool) (h : (gb10.core x925Pe).implemented f = some v) :
    (witnessCore.implemented f).getD false = v := by
  revert v; cases f <;> decide

theorem matched : MatchesChipFull gb10 stS.regs := by
  refine ⟨x925Pe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro f v h
    have bound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
      cases f <;> decide
    have inv : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by
      cases f <;> rfl
    change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = v
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv]
    exact x925_feat f v h
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

/-- The core is a Cortex-X925 (MIDR part number 0xd85). -/
theorem midr : stS.regs.bank_BitVec_64 .MIDR_EL1 = IsaWitness.Chip.GB10.midrX925 := by decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessX
