/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.E2.Wrapper
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObjState

open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildLocs)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.E2.Witness
open CertiFFI.Card.Interrupt.Entry
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Linux.SealK
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model S3Rebuild S3RebuildCfg ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open Callees
abbrev cs : State := compState
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

/-- The synthetic caller has one page above SP. Give the probe two extra
pages below the original lower bound. Reservation does not imply residency. -/
def wide : LaunchRecord := { record with stackLo := record.stackLo - 8192 }

def afterSeal : LinuxK := sealK { pins with
    stackReserve := fun v => wide.stackLo.toNat ≤ v.toNat ∧ v.toNat < wide.stackHi.toNat
    stackLimit := wide.stackHi.toNat - wide.stackLo.toNat }

def beforeSeal : LinuxK :=
  { afterSeal with seccompFilters := [], noNewPrivs := false, mlockedAll := false }

def regs (a : Site) (ptr status : VA) : Vector VA 31 :=
  ((cs.regs.gpr.setIfInBounds 0 status).setIfInBounds 1 ptr).setIfInBounds 30 (wide.base + a.link)

def machine (a : Site) (ptr status : VA) := edit cs (wide.base + a.entry) (regs a ptr status)

variable (a : Site) (ptr status : VA)

theorem reset : seeReset (machine a ptr status) = machine a ptr status := by
  unfold machine cs
  rw [seeReset_edit, resetState]

theorem controls : Agree rebuildLocs (seeReset cs).regs (seeReset (machine a ptr status)).regs := by
  rw [reset, resetState]
  exact agree_edit _ _ _ (by decide +kernel) (by decide +kernel)

theorem config (q : VA) : cfgAt (machine a ptr status) q = cfgAt cs q := by
  have h := cfgAt_of_agree (controls a ptr status) q
  rw [reset, resetState] at h
  exact h

theorem bytes (q : VA) : userMem (machine a ptr status) q = userMem cs q :=
  IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (config a ptr status) (edit_mem _ _ _) q

theorem word (p w : VA)
    (h : ∀ i : Fin 8, (pageClass (page (p + BitVec.ofNat 64 i.val))).isSome = true ∧
      virtualByte (p + BitVec.ofNat 64 i.val) = octet w i.val) : WordAt (machine a ptr status) p w := by
  have hw := IsaWitness.Release.Export.SvebAbiView.read64_of_bytes w
    (CertiFFI.Card.OS.Standard.abiView (userSide (machine a ptr status))) 0 p (by
      intro i hi
      rw [Nat.zero_add]
      exact (bytes a ptr status _).trans ((compMem (h ⟨i,hi⟩).1).trans (congrArg some (h ⟨i,hi⟩).2)))
  have idw : w.extractLsb' 0 64 = w := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [idw] at hw
  exact hw

theorem image : ImageAt wide (machine a ptr status) where
  readOnly := by
    intro j hj
    obtain ⟨b, hb, hm⟩ := compImage.readOnly j hj
    exact ⟨b, hb, (bytes a ptr status _).trans hm⟩
  text := by
    have hop : Step.Hop cs (machine a ptr status) := ⟨takenInv_edit _ _ _, config a ptr status⟩
    rw [reset]
    have old := compImage.text
    rw [resetState] at old
    intro i hi
    obtain ⟨data, fetch, backed⟩ := old i hi
    exact ⟨(bytes a ptr status _).trans data, Step.Hop.fetchable hop fetch, Step.FetchBacked.hop hop backed⟩
  got := word a ptr status _ _ (by decide +kernel)
  slot := word a ptr status _ _ (by decide +kernel)
  bound := compImage.bound
  aligned := compImage.aligned

theorem touchValid : touchSite.Valid :=
  ⟨by unfold InText; decide +kernel, by unfold InText; decide +kernel, by decide +kernel⟩

theorem sealValid : sealSite.Valid :=
  ⟨by unfold InText; decide +kernel, by unfold InText; decide +kernel, by decide +kernel⟩

theorem sealBinding : sealSite.entry = BitVec.ofNat 64 Facts.v1Seal ∧
    sealSite.link = BitVec.ofNat 64 Facts.postSealRootOff := by decide +kernel

private theorem covers {lo sp hi : VA} {depth : Nat}
    (hl : lo.toNat + depth ≤ sp.toNat) (hh : sp.toNat ≤ hi.toNat) :
    ∀ v, CertiFFI.Card.StackScratch sp depth v →
      lo.toNat ≤ v.toNat ∧ v.toNat < hi.toNat := by
  rintro v ⟨i, hi', rfl⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem entry {depth : Nat} (hd : depth ≤ touchDepth) (valid : a.Valid)
    (k : LinuxK) (hk : k = beforeSeal ∨ k = afterSeal) :
    Entry a depth wide k (machine a ptr status) where
  valid := valid
  image := image a ptr status
  pc := rfl
  link := by
    change (regs a ptr status)[30] = _
    rfl
  el := by change cs.regs.PSTATE.EL = _; decide +kernel
  stack := by
    have h : wide.stackLo.toNat + touchDepth ≤ cs.regs.SP_EL0.toNat := by decide +kernel
    exact ⟨by change cs.regs.SP_EL0.toNat % 16 = 0; decide +kernel,
      Nat.le_trans (Nat.add_le_add_left hd _) h, by
        change cs.regs.SP_EL0.toNat ≤ wide.stackHi.toNat; decide +kernel, by decide +kernel⟩
  reserve := by
    have bound : wide.stackLo.toNat + touchDepth ≤ cs.regs.SP_EL0.toNat := by decide +kernel
    have upper : cs.regs.SP_EL0.toNat ≤ wide.stackHi.toNat := by decide +kernel
    have h := covers (Nat.le_trans (Nat.add_le_add_left hd _) bound) upper
    rcases hk with rfl | rfl <;> exact h
  thread := by rcases hk with rfl | rfl <;> rfl
  filter := rfl
  normal := by rcases hk with rfl | rfl <;> rfl
  privateProcess := by rcases hk with rfl | rfl <;> rfl

theorem touchJoint :
    Entry touchSite touchDepth wide beforeSeal (machine touchSite 0 1) ∧ BeforeSeal beforeSeal ∧
    ¬ Entry touchSite touchDepth record beforeSeal (machine touchSite 0 1) := by
  refine ⟨entry _ _ _ (Nat.le_refl _) touchValid _ (.inl rfl), rfl, fun bad => ?_⟩
  have small : ¬ record.stackLo.toNat + touchDepth ≤ cs.regs.SP_EL0.toNat := by decide +kernel
  exact small bad.stack.2.1

theorem sealJoint :
    Entry sealSite sealDepth wide beforeSeal (machine sealSite 0 1) ∧ BeforeSeal beforeSeal ∧
    Entry sealSite sealDepth wide afterSeal (machine sealSite 0 1) ∧ ¬ BeforeSeal afterSeal :=
  ⟨entry _ _ _ (by decide) sealValid _ (.inl rfl), rfl,
    entry _ _ _ (by decide) sealValid _ (.inr rfl), by unfold BeforeSeal; change ¬ [SignerV1Filter.v2Prog] = []; simp⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.E2.Witness
end
