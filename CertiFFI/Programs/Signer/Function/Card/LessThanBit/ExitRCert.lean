/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitnessB
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitnessC
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitness
/-!
# D2483 W2. Guarded fault exits at word zero

At each model state, the PC is tied to the same base as the card view. Both
states satisfy the classifier hypotheses and fail the resident view at that site.
The poll returned false and residency failed, excluding the interrupt branch
of `card_exit_classify_at`. The fetch translation selects the guarded arm defined in `ExitAt`.
`FetchExitAt` requires an unmapped PC. `DataExitAt` requires all four fetch bytes
to be mapped and the load data to be missing. The unguarded `card_exit_classify`
is weaker because it discards those fetch conditions.
These model witnesses carry no image-binding claim.
-/
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbData (stS limbA)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness (stF)
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRCert
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open ExitRB
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- At word zero, the live card hypotheses and the selected exit hold in the same run. -/
theorem armB :
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧ (0 : Nat) < 35 ∧
    InvR I0 hI0 (real := Rat) FormInventory.fullInventory 0 0 0 0 0 0 0 0
      (track stF.regs.gpr) 0 stF ∧
    XViewR 0x1000#64 (track stF.regs.gpr).x0 (track stF.regs.gpr).x1 0 0 0 0 0 0 0 0 stF ∧
    ¬ XView 0x1000#64 (track stF.regs.gpr).x0 (track stF.regs.gpr).x1 0 0 0 0 0 0 0 0 stF ∧
    stF.regs._PC = 0x1000#64 + BitVec.ofNat 64 (4 * 0) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset stF) ∧
    (track stF.regs.gpr).x0.toNat + 40 ≤ 2 ^ 55 ∧ (track stF.regs.gpr).x1.toNat + 40 ≤ 2 ^ 55 ∧
    HostCfg (seeReset stF) ∧ IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset stF).regs ∧
    Polled stF ∧ ¬ TouchedRes 0 (seeReset stF) ∧
    ∃ t, (__TopLevel (real := Rat) () : SailM Unit) (seeReset stF) = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 ∧ FetchExitAt stF t ∧ ¬ DataExitAt 0 stF t := by
  obtain ⟨hinv, view, site, host, quiet, hmiss, t, run, ne⟩ := ExitRWitnessB.joint Rat
  obtain ⟨sep, ha, hb⟩ := view.classifyInputs
  have absent : ¬ TouchedRes 0 (seeReset stF) := by
    intro h
    have h0 := h.1 0 (by decide)
    simp [hmiss] at h0
  refine ⟨IsaWitness.Export.C2.cfgAtControlLocal, IsaWitness.Export.S4.s4_fetchInstr,
    by decide, hinv, view, ExitRWitnessB.contrast, site, sep, ha, hb, host, quiet,
    ExitRWitnessB.polled, absent, t, run, ne, ?_⟩
  rcases card_exit_classify_at I0 hI0 FormInventory.fullInventory 0 0 0 0 0 0 0 0
      (track stF.regs.gpr) IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      0 (by decide) stF t hinv sep ha hb host quiet run ne with ⟨h | h, _⟩ | b | c
  · exact absurd h absent
  · exact absurd ExitRWitnessB.polled h
  · exact ⟨b, b.not_data⟩
  · have h := c.1 0 (by decide)
    simp [hmiss] at h

/-- At word zero, the live card hypotheses and the selected exit hold in the same run. -/
theorem armC :
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧ (0 : Nat) < 35 ∧
    InvR I0 hI0 (real := Rat) FormInventory.fullInventory limbA 0 0 0 0 0 0 0
      (track stS.regs.gpr) 0 stS ∧
    XViewR 0x48#64 (track stS.regs.gpr).x0 (track stS.regs.gpr).x1 limbA 0 0 0 0 0 0 0 stS ∧
    ¬ XView 0x48#64 (track stS.regs.gpr).x0 (track stS.regs.gpr).x1 limbA 0 0 0 0 0 0 0 stS ∧
    stS.regs._PC = 0x48#64 + BitVec.ofNat 64 (4 * 0) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset stS) ∧
    (track stS.regs.gpr).x0.toNat + 40 ≤ 2 ^ 55 ∧ (track stS.regs.gpr).x1.toNat + 40 ≤ 2 ^ 55 ∧
    HostCfg (seeReset stS) ∧ IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset stS).regs ∧
    Polled stS ∧ ¬ TouchedRes 0 (seeReset stS) ∧
    ∃ t, (__TopLevel (real := Rat) () : SailM Unit) (seeReset stS) = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 ∧ DataExitAt 0 stS t ∧ ¬ FetchExitAt stS t := by
  obtain ⟨hinv, view, site, _, _, _, host, quiet, mapped, hmiss, t, run, ne⟩ := ExitRWitnessC.joint Rat
  obtain ⟨sep, ha, hb⟩ := view.classifyInputs
  have absent : ¬ TouchedRes 0 (seeReset stS) := hmiss
  refine ⟨IsaWitness.Export.C2.cfgAtControlLocal, IsaWitness.Export.S4.s4_fetchInstr,
    by decide, hinv, view, ExitRWitnessC.contrast.2, site, sep, ha, hb, host, quiet,
    ExitRWitnessC.polled, absent, t, run, ne, ?_⟩
  rcases card_exit_classify_at I0 hI0 FormInventory.fullInventory limbA 0 0 0 0 0 0 0
      (track stS.regs.gpr) IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      0 (by decide) stS t hinv sep ha hb host quiet run ne with ⟨h | h, _⟩ | b | c
  · exact absurd h absent
  · exact absurd ExitRWitnessC.polled h
  · have h := mapped 0 (by decide)
    have bad := b.1
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbData.seeReset_stS] at bad
    simp [bad] at h
  · exact ⟨c, fun b => b.not_data c⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRCert
