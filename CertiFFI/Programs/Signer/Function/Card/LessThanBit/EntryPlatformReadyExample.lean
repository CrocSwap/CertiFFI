/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformReady
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformChipExample

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10 ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- One synthetic state, the same selected match and the same fetch descriptor
for both entry projections. Discard the example's width proof and rederive it. -/
theorem readyExample :
    ChipConfAt stS ∧ HostCfg (seeReset stS) ∧ IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset stS) ∧
    IsaWitness.Std.Cycle.Proof.CfgScope (seeReset stS) ∧
    ∃ (cfg : Translate.Cfg) (access : AccessDescriptor),
      ifetchAcc (seeReset stS) = some access ∧
      Translate.InScope (seeReset stS) (seeReset stS).regs._PC access cfg ∧ cfg.oaBits < 56 := by
  obtain ⟨pe, cpu, sve, fw, _, chipOK⟩ := chipExample
  have m := selectedMatch (s := stS) pe cpu sve
  obtain ⟨_, _, fetch, hscope, _⟩ := cfg0
  have controls : IsaWitness.Release.EntryScopeFields stS := by constructor <;> decide +kernel
  exact ⟨chipOK, hostAt (s := stS) m hscope.execEL0 fw.ns (by decide +kernel) tge irq,
    userAt (s := stS) m (by decide +kernel) (by decide +kernel) (by decide +kernel),
    scopeAt m controls fetch hscope⟩

theorem irqReject {s : State}
    (h : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 1#1) :
    ¬ HostCfg (seeReset s) := by
  intro host
  have zero : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1 := host.2.2
  exact (by decide : (1#1 : BitVec 1) ≠ 0#1) (h.symm.trans zero)

theorem wrongEL {s : State} (h : s.regs.PSTATE.EL ≠ 0#2)
    {c : Translate.Cfg} {acc : AccessDescriptor} :
    ¬ Translate.InScope s s.regs._PC acc c :=
  fun hscope => h hscope.execEL0

theorem unsetCount {s : State} (h : s.regs.bank_Int .NUM_WATCHPOINTS = -1) :
    ¬ IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) :=
  fun user => user.1.2.1 h

theorem enabledSpm {s : State}
    (h : (s.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 1#1) :
    ¬ IsaWitness.Release.EntryScopeFields s :=
  fun control => (by decide : (1#1 : BitVec 1) ≠ 0#1) (h.symm.trans control.enSpm)

theorem ditReject {s : State} (h : featureAt s.regs .FEAT_DIT = false) :
    ¬ ChipConfAt s :=
  fun c => Bool.noConfusion (h.symm.trans c.feat.1)

theorem gcsReject {s : State} (h : featureAt s.regs .FEAT_GCS = true) :
    ¬ ChipConfAt s :=
  fun c => Bool.noConfusion (h.symm.trans c.featOff.2.1)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
