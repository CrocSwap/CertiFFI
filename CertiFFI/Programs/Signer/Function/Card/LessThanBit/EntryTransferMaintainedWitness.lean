/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSystemWitness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferEndpointWitness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferMaintained

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
set_option autoImplicit false

set_option maxRecDepth 20000 in
theorem on_core (cpu : Nat) : (V1Cfg.gb10Chip (featureAt stS.regs)).onCore cpu stS := by
  refine ⟨matched, ?_⟩
  unfold OSWitness.Chip.idViewOf V1Cfg.gb10IdView
  congr 1 <;> decide +kernel

set_option maxRecDepth 20000 in
theorem quiet : V1.v1Observers.Quiet stS := by
  refine ⟨fun _ => maintained.noStep, fun _ _ => maintained.debugOff,
    fun _ => maintained.pmuUserOff, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  all_goals simp only [ExtDebugQuiet, List.mem_cons, List.not_mem_nil, or_false]
  · intro a h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro a h; rcases h with rfl | rfl <;> decide +kernel
  · intro a h; exact maintained.software.atoms _ (List.mem_of_mem_take h)

set_option maxRecDepth 30000 in
/-- The earlier synthetic wake uses a different register file. Its Linux
resume invariant alone cannot supply the V1 identity view. -/
theorem wake_id_mismatch (tid cpu : Nat) (features : ArmFull.Feature → Bool) :
    let u := Evidence.Release.Export.LtbSealWitness.stS
    linuxResumeInv u (kW tid) tid ∧ ¬ (V1Cfg.gb10Chip features).onCore cpu u := by
  refine ⟨resumeInv_stS tid, fun h => ?_⟩
  have diff : (OSWitness.Chip.idViewOf Evidence.Release.Export.LtbSealWitness.stS).ctr ≠
      (V1Cfg.gb10IdView features).ctr := by
    change _ ≠ OSWitness.Generated.ctr
    decide +kernel
  exact diff (congrArg OSWitness.Chip.IdView.ctr h.2)

set_option maxRecDepth 30000 in
theorem resume_inv_matched (tid : Nat) : linuxResumeInv stS (kW tid) tid :=
    ⟨⟨el, by decide +kernel, maintained.noStep⟩,
      fun _ _ _ => ⟨V1LaunchK.fullRegion, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      rfl, ⟨maintained.software.edscrNonDebug, maintained.software.mair,
        maintained.software.e0pd1, by decide +kernel⟩, maintained.dataBacked⟩

open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Programs.Signer.Function.Deploy
set_option maxRecDepth 30000 in
/-- Joint local resume inputs for the V1 deployment constructor. CPU 5
passes the OS id check but fails the physical core match. No execution,
post-seal write or actual ERET is asserted here. -/
theorem resume_inputs (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer) (runs : RealRun → Prop) :
    ∃ (D : DeploymentConstraints (linuxOS vvar vdso fa)) (pe : Fin gb10.peCount),
      linuxResumeInv stS (kW tid) tid ∧ D.observers.Quiet stS ∧
      pe.val ∈ D.placement.cpus ∧ D.chip.onCore pe.val stS ∧
      CoreMatches (gb10.core pe) stS.regs ∧ SysCfgR stS ∧ SysCfgM stS ∧
      5 ∈ D.placement.cpus ∧ D.chip.onCore 5 stS ∧
      ¬ CoreMatches (gb10.core ⟨5, by decide⟩) stS.regs := by
  let features := featureAt stS.regs
  let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
    (V1Cfg.gb10Chip_agree features _)
    (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
  obtain ⟨pe, cpu, sve, fw, counts, -⟩ := EntryPlatform.chipExample
  have placed : pe.val ∈ D.placement.cpus := List.mem_range.mpr pe.isLt
  obtain ⟨_, last, next, _, _, _, branch, legal⟩ := initial_input
  have controls : IsaWitness.Release.EntryScopeFields stS := by constructor <;> decide +kernel
  have inv := resume_inv_matched tid
  obtain ⟨sys, mem⟩ := sys_at_resume D (inv) quiet pe placed (on_core pe.val)
    cpu sve fw counts (by decide +kernel) tge irq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) controls emu (by decide +kernel) last next branch legal rdd_stM
  exact ⟨D, pe, inv, quiet, placed, on_core _, cpu, sys, mem,
    List.mem_range.mpr (by decide), on_core _, EntryPlatform.wrongPe⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
