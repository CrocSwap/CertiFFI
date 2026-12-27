/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.Standard.V1WitnessDefs
open OSWitness.Standard.V1W11M (stM)
@[expose] public section
namespace CertiFFI.Card.OS.Standard.V1Witness
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open CertiFFI.Card.OS.Standard.V1W11M renaming stM → st
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem st_extDebug : ExtDebugQuiet st := by
  have h : (IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9).all
      (·.holds st.regs) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem st_linuxCfg : LinuxCfg st where
  edscrNonDebug := by decide +kernel
  mair := by
    unfold IsaWitness.Std.MairEncodingsWellFormed IsaWitness.Std.MairByteOk; decide +kernel
  e0pd1 := by
    unfold IsaWitness.Std.Cycle.EL0E0pd1 IsaWitness.Std.Cycle.EL0E0pd1Of; decide +kernel
  noAlignCheck := by decide +kernel

theorem st_matched : MatchesChipFull gb10 st.regs := by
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

theorem st_quiet : v1Observers.Quiet st :=
  ⟨fun _ => by decide +kernel,
   fun _ _ => CertiFFI.Card.OS.Standard.V1W11M.off,
   fun _ => by unfold IsaWitness.Std.PerfUserAccessOff; decide +kernel,
   fun _ => by decide +kernel,
   fun _ => by decide +kernel,
   fun _ => st_extDebug⟩

/-- The witness shows GB10's measured EL0 ID view, with its own feature table as `F₀`. -/
theorem st_idView : OSWitness.Chip.idViewOf st = gb10IdView (IsaWitness.Std.featureAt st.regs) := by
  have c : st.regs.bank_BitVec_64 .CTR_EL0 = OSWitness.Generated.el0.ctr := by decide +kernel
  have d : st.regs.bank_BitVec_64 .DCZID_EL0 = OSWitness.Generated.el0.dczid := by decide +kernel
  have f : st.regs.bank_BitVec_64 .CNTFRQ_EL0 = OSWitness.Generated.el0.cntfrq := by decide +kernel
  unfold OSWitness.Chip.idViewOf gb10IdView
  rw [c, d, f]
  rfl

/-- **N1'.** The whole v1 resume invariant, the observer policy, the chip match (with the measured
ID view, D2052) and the emulator switch are jointly satisfiable. -/
theorem v1_resume_nonvacuous :
    ∃ (F₀ : ArmFull.Feature → Bool) (s : State) (k : LinuxK), linuxResumeInv s k 0 ∧
      v1Observers.Quiet s ∧ (∃ c ∈ v1Placement.cpus, (gb10Chip F₀).onCore c s) ∧
      IsaWitness.Std.Cycle.ModelEmulatorOff s := by
  obtain ⟨_, k₀, _, _⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  refine ⟨_, st, { k₀ with regions := fun _ => some fullRegion, pacKeys := fun _ => pacKeysOf st },
    ⟨?_, ?_, rfl, st_linuxCfg, CertiFFI.Card.OS.Standard.V1W11M.dataBacked⟩, st_quiet,
    ⟨0, by decide, st_matched, st_idView⟩, ?_⟩
  · unfold OSWitness.Contract.ResumeBase; decide +kernel
  · intro va e _
    exact ⟨fullRegion, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · unfold IsaWitness.Std.Cycle.ModelEmulatorOff; decide +kernel

/-- **D2055 (B) non-vacuity.** For every declared footprint, a Linux launch whose kernel record is
grounded at `v1Deploy`'s declaration (`LaunchGroundAt`: the main thread owns exactly `fp s`, no
other thread owns anything, and there is no synchronization location, as v1 declares none). The
launch is `linuxLaunch_init_admits`'s with the ghost records set; `linuxLaunch.init` does not read
them. -/
theorem v1_launchGround_nonvacuous (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (path : List UInt8)
    (fp : State → List Buffer) (chip agree mt) (E : RealRun → Prop) :
    ∃ s k tid, (linuxOS vvar vdso fa).launch.init s k tid ∧
      LaunchGroundAt (linuxOS vvar vdso fa)
        (v1Deploy (linuxOS vvar vdso fa) path fp chip agree mt E) s k tid := by
  classical
  obtain ⟨s, k, tid, h⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  refine ⟨s, { k with owner := fun va => if InBuffers (fp s) va then some tid else none,
                      syncSet := fun _ => False }, tid, h, ?_, ?_, ?_⟩
  · intro va
    show ((if InBuffers (fp s) va then some tid else none) = some tid ∧ ¬ False) ↔
      InBuffers (fp s) va
    by_cases hv : InBuffers (fp s) va <;> simp [hv]
  · intro tid' va hne hown
    change (if InBuffers (fp s) va then some tid else none) = some tid' ∧ ¬ False at hown
    split at hown
    · exact hne (Option.some.inj hown.1).symm
    · exact absurd hown.1 (by simp)
  · intro va
    show False ↔ InBuffers [] va
    exact ⟨False.elim, fun ⟨_, hb, _⟩ => absurd hb List.not_mem_nil⟩

end CertiFFI.Card.OS.Standard.V1Witness
end
