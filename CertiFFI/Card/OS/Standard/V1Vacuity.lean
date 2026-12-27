/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.V1VacuityDefs
open OSWitness.Standard.V1W11M (stM)
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.Standard.V1Vacuity
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Contract OSWitness.Chip
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open CertiFFI.Card.OS.Standard.V1W11M renaming stM → st
open Sail ArmFull ArmFull.Functions
open Sail.ConcurrencyInterfaceV1 (RegMap)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
theorem stCtr_matched : MatchesChipFull gb10 stCtr.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
    change witnessCore.implemented f = some v at h
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv, h, Option.getD_some]
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

/-- **Matching the profile does not give `agree`**: two GB10-matching states on core 0 disagree on
`CTR_EL0`. This is why `V1Cfg.gb10Chip` also pins the ID view (D2052). -/
theorem not_agree :
    ¬ (⟨fun _ s => MatchesChipFull gb10 s.regs⟩ : ChipAssumptions).AgreeOn v1Placement.cpus := by
  intro h
  have e := congrArg IdView.ctr
    (h 0 (by decide) 0 (by decide) st stCtr CertiFFI.Card.OS.Standard.V1Witness.st_matched stCtr_matched)
  change st.regs.bank_BitVec_64 .CTR_EL0 = ctrBank .CTR_EL0 at e
  rw [ctrBank, RegMap.set_same] at e
  exact absurd e (by decide +kernel)

/-- **`launchFootprints` is false** at `linuxOS`, for every footprint: a Linux launch whose kernel
record makes every address a sync location, while v1 declares none. This is why the
`DeploymentConstraints.launchFootprints` field is gone: the grounding is now part of the trusted
run shape (`Premise.LaunchGround` in `SeqAArch64`, Doug D2055 (B)), witnessed by
`V1Witness.v1_launchGround_nonvacuous`. -/
theorem launchFootprints_false (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer)
    (lf : ∀ s k tid, (linuxOS vvar vdso fa).launch.init s k tid →
      (∀ va, (linuxOS vvar vdso fa).threads.footprint k tid va ↔
        InBuffers ((v1LaunchCfg path fp).footprint0 s) va) ∧
      (∀ tid' va, tid' ≠ tid → ¬ (linuxOS vvar vdso fa).threads.footprint k tid' va) ∧
      (∀ va, (linuxOS vvar vdso fa).threads.syncLocs k va ↔
        InBuffers ((v1LaunchCfg path fp).syncLocs0 s) va)) : False := by
  obtain ⟨s, k, tid, h⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  have := ((lf s { k with syncSet := fun _ => True } tid h).2.2 0).mp trivial
  obtain ⟨_, hb, _⟩ := this
  exact absurd hb (List.not_mem_nil)

end CertiFFI.Card.OS.Standard.V1Vacuity
