/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.MachineProfile
public import CertiFFI.Card.Interrupt.Entry.ChipReady
public import IsaWitness.ModelIface.Arch.Export.CardArch
import CertiFFI.Card.Rules.Release.Export.S3RebuildR
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.C3
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.FetchWordCfg

public section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Chip IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000

variable {s entry : State}

theorem originUniform {v w : VA} {c d : Translate.Cfg}
    (x : cfgAt s v = some c) (y : cfgAt s w = some d) :
    c.ee = d.ee ∧ c.ha = d.ha ∧ c.hd = d.hd :=
  (IsaWitness.Export.C3.cfgAtSharedWalkControls _ _ _ _ _ x y).2

theorem originBounds {v : VA} {c : Translate.Cfg} (cfg : cfgAt s v = some c) :
    12 ≤ c.iaBits ∧ 12 ≤ c.oaBits := by
  have wf := IsaWitness.ModelIface.Arch.Export.CardArch.cfgAt_wf cfg
  have h : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  exact ⟨Nat.le_trans h wf.2.1,Nat.le_trans h wf.2.2⟩

theorem originPage (s : State) (v : VA) (i : Nat) (h : v.toNat % 4096 + i < 4096) :
    cfgAt s (BitVec.ofNat 64 (v.toNat + i)) = cfgAt s v := by
  apply IsaWitness.Std.UserView.cfgAt_sameVARange
  rw [← BitVec.testBit_toNat,← BitVec.testBit_toNat,BitVec.toNat_ofNat,
    Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  rw [show (v.toNat + i) % 2^64 / 2^55 = v.toNat / 2^55 by omega]

theorem MachineProfile.noGic (h : MachineProfile entry s) {v : VA} {p : Nat}
    (read : el0ReadPA? s v = some p) : p >>> 16 ≠ ArmFull.Functions.GIC_BASE.toNat := by
  have tr : el0ReadPA? (resetSeeV42 s) v = some p := ((WalkFrame.reset s).read v).trans read
  unfold el0ReadPA? at tr
  obtain ⟨c,cfg⟩ := Option.isSome_iff_exists.mp (h.backing.cfg v)
  simp only [cfg,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at tr
  obtain ⟨⟨a,u⟩,res,eq⟩ := tr
  cases eq
  obtain ⟨attrs,n,g,alts⟩ := IsaWitness.Release.Export.S3RebuildR.okResult_alts res
  have ram := (h.backing.pageBacked v c cfg ⟨false,true,false,true⟩ rfl
    ⟨.ok a attrs n g,u⟩ (by rw [alts]; exact .head _) a attrs n g rfl).2 (a % 4096) (by omega)
  rw [show pageBase a + a % 4096 = a by unfold pageBase; omega] at ram
  have off := ram.2
  simp only [isMMIO,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
  exact off.1

/-- A feature that `claimRows` lists as absent is absent in `s`. -/
theorem MachineProfile.disabled (h : MachineProfile entry s)
    (facts : Entry.CoreFacts entry.regs) {f : Feature}
    (off : (f, false) ∈ Entry.claimRows) :
    featureAt s.regs f = false := by
  have eq := congrArg Regs.FeatureImpl
    (h.replay.1.fields (.field .FeatureImpl) (by decide +kernel))
  change s.regs.FeatureImpl = entry.regs.FeatureImpl at eq
  unfold featureAt
  rw [eq]
  exact facts.get off

/-- `MachineProfile.disabled` for either value: a feature that `claimRows` lists with `v`
reads `v` in `s`. -/
theorem MachineProfile.feature (h : MachineProfile entry s)
    (facts : Entry.CoreFacts entry.regs) {f : Feature} {v : Bool}
    (on : (f, v) ∈ Entry.claimRows) :
    featureAt s.regs f = v := by
  have eq := congrArg Regs.FeatureImpl
    (h.replay.1.fields (.field .FeatureImpl) (by decide +kernel))
  change s.regs.FeatureImpl = entry.regs.FeatureImpl at eq
  unfold featureAt
  rw [eq]
  exact facts.get on

end CertiFFI.Card.Interrupt
end
