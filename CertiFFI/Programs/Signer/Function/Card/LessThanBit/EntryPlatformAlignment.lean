/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformMemory
import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

open IsaWitness.Release.Export.SveV1Closed (step_S3MemHelpers)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Regime IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10 ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false

/-- At the signer's EL20 host regime, the model reads SCTLR_EL2.A.
Any link from kernel programming of SCTLR_EL1 requires separate evidence. -/
theorem alignmentAt {q : State} (host : HostCfg q) (el : q.regs.PSTATE.EL = EL0)
    (mode : noAArch32Above q.regs) :
    Translate.runVal (AlignmentEnforced ()) q =
      some (_get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get q.regs) == 1#1) := by
  letI := IsaWitness.Std.SveV1.stepSupplier
  rw [step_S3MemHelpers.alignmentEnforced_of_regime el mode (reg := .Regime_EL20) rfl host.1]
  rfl

/-- F4 with the host control supplied at this endpoint. -/
theorem sysMemoryHost {s : State} (m : MatchesChipFull gb10 s.regs)
    (host : HostCfg (seeReset s)) (el : s.regs.PSTATE.EL = EL0)
    (clear : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get s.regs) = 0#1)
    (disjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (data : DataMemoryBacked (seeReset s)) : SysCfgM s := by
  refine sysMemoryAt m disjoint ?_ data
  have h : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1 := clear
  rw [alignmentAt host el (entryCore s m).intCfg.1.2.2.1, h]
  rfl

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
