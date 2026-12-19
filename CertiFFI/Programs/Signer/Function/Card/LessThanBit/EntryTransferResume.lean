/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.WalkCongr
public import CertiFFI.Card.Rules.Release.Export.CT0LdpHcall
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
set_option autoImplicit false

private theorem mem_pending (u : State) :
    ({ u with regs := Register.BTypeNext.set 1#2 u.regs } : State).mem = u.mem := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The Linux resume invariant alone does not force a cleared next type.
This is a state counterexample, with no claim of actual ERET reachability. -/
theorem pending_resume (tid : Nat) :
    ∃ s : State, linuxResumeInv s (kW tid) tid ∧ (userSide s).regs = (userSide stS).regs ∧
      Register.BTypeNext.get (seeReset s).regs = 1#2 ∧
      ∀ base pa pb, ¬ CardEntryS base pa pb s := by
  let s := { stS with regs := Register.BTypeNext.set 1#2 stS.regs }
  refine ⟨s, ?_, rfl, rfl, fun _ _ _ h => ?_⟩
  · obtain ⟨base, _, keys, cfg, db⟩ := resumeInv_stS tid
    have hc : ∀ va, Translate.cfgAt s va = Translate.cfgAt stS va :=
      IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
        ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl⟩
    have hm := mem_pending stS
    have le : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) s = some false := by
      intro k
      cases k <;> decide +kernel
    exact ⟨base, fun _ _ _ => ⟨OSWitness.Standard.V1LaunchK.fullRegion, rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, keys,
      ⟨cfg.edscrNonDebug, cfg.mair, cfg.e0pd1, by decide +kernel⟩,
      dataMemoryBacked_of_cfg_mem (s := stS) (t := s) hc hm le db⟩
  · have bad : (1#2 : BitVec 2) = 0#2 := h.btypeNext
    cases bad

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
