/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunReachExec
public import CertiFFI.Card.Interrupt.Template
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.BranchChip

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt IsaWitness.Chip
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

theorem gb10_tme_off : ∀ i : Fin 20,
    (GB10.core i).implemented .FEAT_TME = some false := by decide +kernel

/-- Branch, conditional-select and system-register side conditions at
either decoder, using its own prefix and the entry profile. -/
theorem decoderFeatures {entry s m : State} {i : Fin 20} {c : Translate.Cfg}
    (chip : CoreMatches (GB10.core i) entry.regs)
    (tpl : Template entry s) (frame : ReachFrame s m c) :
    Register.SPESampleInFlight.get m.regs = false ∧
    featureAt m.regs .FEAT_BRBE = false ∧ featureAt m.regs .FEAT_GCS = false ∧
    featureAt m.regs .FEAT_TME = false := by
  have early :=
    congrArg Regs.FeatureImpl (tpl.fields (.field .FeatureImpl) (by decide +kernel))
  have late :=
    congrArg Regs.FeatureImpl (frame.agree (ls := [.field .FeatureImpl])
      (by decide +kernel) _ (.head _))
  change s.regs.FeatureImpl = entry.regs.FeatureImpl at early
  change s.regs.FeatureImpl = m.regs.FeatureImpl at late
  have eq (x : Feature) : featureAt m.regs x = featureAt entry.regs x := by
    unfold featureAt
    rw [← late,early]
  obtain ⟨brbe,gcs⟩ := branchFeatures chip
  simp only [eq]
  exact ⟨frame.ready.1.off.speIdle,brbe,gcs,chip.2.2 _ _ (gb10_tme_off i)⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
