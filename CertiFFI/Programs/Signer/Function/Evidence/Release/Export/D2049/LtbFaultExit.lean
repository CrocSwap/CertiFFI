/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit
/-! D2479. The card-side view at the existing B witness. PC is on an unmapped
page, while the descriptor separation and host regime survive the PC change. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultExit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem readDescDisjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint stF := by
  intro x y c pa hc hp a ha i hi
  rw [cfgAt_stF] at hc
  unfold el0ReadPA? at hp
  rw [cfgAt_stF, memOf_stF] at hp
  rw [memOf_stF] at ha
  exact LtbWitness.readDescDisjoint x y c pa hc hp a ha i hi

/-- The host regime and the TGE route hold together at this cycle start. -/
theorem host :
    (∀ x c, cfgAt stF x = some c → c.regime = .Regime_EL20) ∧
    _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stF.regs) = 1#1 := by
  refine ⟨?_, by decide +kernel⟩
  intro x c hc
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves stF x with h | h <;> rw [h] at hc
  all_goals
    have he := congrArg (Option.map Cfg.regime) hc
    exact Option.some.inj (he.symm.trans (by rfl))

theorem missing : el0FetchPA? stF stF.regs._PC = none := by
  unfold el0FetchPA?
  rw [memOf_stF, LtbWitness.mem]
  decide +kernel

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP stF := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP
  decide +kernel

theorem emu : ModelEmulatorOff stF := by
  unfold ModelEmulatorOff
  decide +kernel

theorem readAt : ∀ x : BitVec 64, el0ReadByte? stF x = el0ReadByte? LtbWitness.stC x := by
  intro x
  unfold el0ReadByte?
  rw [cfgAt_stF, memOf_stF, mem_stF]

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultExit
