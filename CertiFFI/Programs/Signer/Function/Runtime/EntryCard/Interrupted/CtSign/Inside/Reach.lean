/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Parts
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Fetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Tables

/-! A state that the signer reached from its start: what an interrupt and a return need there. -/

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Linux OSWitness.Contract OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun (landed Runs)
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

variable (i : Fin 2) {m : Nat} {x : State} {f : BitVec 4} {pc : BitVec 64}

/-- An address below the signer's output, or between the output and the stack. -/
def Apart (v : VA) : Prop := v.toNat < 0x20000000 ∨ 0x20001000 ≤ v.toNat ∧ v.toNat < 0x70000000
instance (v : VA) : Decidable (Apart v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The signer writes nothing there. -/
theorem unwritten {v : VA} (low : Apart v) : ¬ TagClosed signer.writes v := by
  have sg : (Shared.args.sig65).toNat = 0x20000000 := by decide +kernel
  have st : (Shared.args.sp0 - 4128#64).toNat = 0x7000dfe0 := by decide +kernel
  unfold Apart at low
  have go : ∀ (b : VA) (n : Nat) (y : VA), v.toNat < b.toNat ∨ b.toNat + n ≤ v.toNat → b.toNat + n < 2^55 →
      inRange b n y → ¬ IsaWitness.Release.Export.KitMem.TagEq v y := by
    rintro b n _ le fit ⟨j, hj, rfl⟩ tag
    unfold IsaWitness.Release.Export.KitMem.TagEq at tag
    have clear : ∀ w : VA, w.toNat < 2^55 → IsaWitness.Release.Export.KitMem.untag w = w := by
      intro w hw
      apply BitVec.eq_of_toNat_eq
      unfold IsaWitness.Release.Export.KitMem.untag
      rw [BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2^56 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have sum : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [clear v (by omega), clear _ (by omega)] at tag
    rw [tag, sum] at le
    omega
  rintro ⟨y, own, tag⟩
  rcases own with h | h
  · exact go _ _ y (by rw [st]; omega) (by rw [st]; decide) h tag
  · exact go _ _ y (by rw [sg]; omega) (by rw [sg]; decide) h tag

/-- A byte that the signer does not write. -/
theorem byteStill (r : SysRun signer m (start i) x) {v : VA} (low : Apart v) :
    el0ReadByte? x v = el0ReadByte? (start i) v := by
  refine r.frame v ?_ (unwritten low)
  unfold Apart at low
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]

theorem walks (r : SysRun signer m (start i) x) : Walks (start i) (seeReset x) := by
  have w := r.walk
  rw [start_reset] at w
  exact w

/-- What an interrupt needs of the state it arrives in. The mask bit is `mask`. -/
theorem open_ (r : SysRun signer m (start i) x) (mask : x.regs.PSTATE.I = (start i).regs.PSTATE.I) :
    Open x := by
  refine ⟨mask.trans (opened i).unmasked, ?_, fun j hj => ?_⟩
  · have e : userMap (seeReset x) = userMap x := by
      funext v
      have c : cfgAt (seeReset x) v = cfgAt x v := IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset x v
      have m : memOf (seeReset x) = memOf x := rfl
      simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
        UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, c, m]
    exact e.symm.trans ((mapStill i (walks i r)).trans (opened i).map)
  · refine (byteStill i r ?_).trans ((opened i).zero j hj)
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The registers that a return goes to, from the signer's run and its last snapshot. -/
theorem reached (r : SysRun signer m (start i) x) (profile : MachineProfile (start i) x)
    (at_ : x.regs._PC = pc) (btype : x.regs.PSTATE.BTYPE = 0#2) (dit : x.regs.PSTATE.DIT = 1#1)
    (ssbs : x.regs.PSTATE.SSBS = 0#1) (flags : flagsMatch (some f) x) : Reached i f pc x := by
  have a := r.agree
  rw [start_reset] at a
  exact ⟨IsaWitness.Release.Export.CycleKeepsUser.agree_comp a
    (flip (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (ls := IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) (by decide +kernel) x)), profile, r.extra, r.vec, at_, dit, ssbs, btype,
    flags.1, flags.2.1, flags.2.2.1, flags.2.2.2⟩

/-- A real return instruction goes back to this state, and leaves what a program can see. -/
theorem goesBack (runs : Runs f pc) (r : SysRun signer m (start i) x) (h : Reached i f pc x) :
    ∃ t, Return x t := by
  obtain ⟨_, _, _, hyp⟩ := bytes i (walks i r) (fun j hj => by
    have low : Apart (eretVA + BitVec.ofNat 64 j) := by
      have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases c with rfl | rfl | rfl | rfl <;> decide +kernel
    exact (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset x _).trans (byteStill i r low))
  obtain ⟨t, res, regs, mem⟩ := Returned.comes runs
    (Fetch.fetchOk (g := x.regs.gpr) (sp := x.regs.SP_EL0) (fs := x.regs.FPSR) hyp)
  obtain ⟨back, see, idle, _⟩ := h.landing i regs mem
  have ps := see.ps
  refine ⟨t, ⟨_, res⟩, back, idle, ?_, ?_⟩
  · refine Eq.trans ?_ (keys0 i)
    have k : ∀ g sp fs, pacKeysOf { (start i) with regs := HandlerRun.userR f g sp fs pc } = pacKeysOf (start i) := by
      intro g sp fs; unfold pacKeysOf; rw [regs0]; rfl
    refine Eq.trans ?_ (k x.regs.gpr x.regs.SP_EL0 x.regs.FPSR)
    unfold pacKeysOf
    simp only [see.wide _ (show ArmFull.Bank_BitVec_64.APIAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APIAKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APIBKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APIBKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDAKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDBKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APDBKeyLo_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APGAKeyHi_EL1 ≠ _ by decide) (by decide),
      see.wide _ (show ArmFull.Bank_BitVec_64.APGAKeyLo_EL1 ≠ _ by decide) (by decide)]
  · rw [ps]
    refine Eq.trans ?_ (opened i).unmasked
    rw [regs0]; rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
