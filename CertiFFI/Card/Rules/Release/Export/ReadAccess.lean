/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The descriptor part of `InScope`: an EL0, Non-secure, plain GPR/SIMD data access. -/
structure AccScope (acc : AccessDescriptor) : Prop where
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- The state part of `InScope` (every field but `cfg`, `descMem` and the descriptor fields), with
stage 1 enabled for every configuration the state assigns. -/
structure MachineScope (s : State) (acc : AccessDescriptor) : Prop where
  s1on : ∀ (va : BitVec 64) (c : Translate.Cfg), cfgAt s va = some c →
    runVal (ArmFull.Functions.AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (ArmFull.Functions.CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (ArmFull.Functions.AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨
        ArmFull.Functions._get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) s = some false

/-- The EL0 unaligned data read of `x` translates (true on Normal memory; an unaligned Device
access takes an alignment fault, `deviceAlignment_alts`). -/
def UnalignedReadOk (s : State) (x : BitVec 64) : Prop :=
  ∀ c : Translate.Cfg, cfgAt s x = some c →
    (okResult (translate c (memOf s) ⟨false, true, false, false⟩ x)).isSome

end CertiFFI.Card.Rules.Release.Export.ReadReadyView
