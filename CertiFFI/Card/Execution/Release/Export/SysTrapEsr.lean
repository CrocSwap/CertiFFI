/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SysTrapPC
import IsaWitness.ModelIface.Step.Export.UserSysSyndrome
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.ModelIface.Step.Export.UserSystemTrap128
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags

public noncomputable section
open IsaWitness
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserSystemTrap128
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open CertiFFI.Card.Execution.Release.Export.SystemTrapProj
namespace CertiFFI.Card.Execution.Release.Export.SysTrapPC
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- The class field of the written ESR value. -/
private theorem esrValue_extract_class (q : EntryQ) (rec : ExceptionRecord) :
    (esrValue q rec).extractLsb' 26 6 = BitVec.ofInt 6 q.ec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold esrValue
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj,
      decide_true,
    Bool.true_and]
  have h1 : ¬ (26 + j < 25) := by omega
  have h2 : ¬ (26 + j - 25 < 1) := by omega
  have h4 : 26 + j - 25 - 1 = j := by omega
  have h5 : 26 + j < 64 := by omega
  simp only [h1, h2, h4, ↓reduceIte]
  simp [h5] <;> intro h <;> omega

/-- The ISS field of the written ESR value is the record's syndrome. -/
private theorem esrValue_extract_iss (q : EntryQ) (rec : ExceptionRecord) :
    (esrValue q rec).extractLsb' 0 25 = rec.syndrome := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold esrValue
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj,
      decide_true,
    Bool.true_and, Nat.zero_add]
  have h5 : j < 64 := by omega
  simp [h5, hj]

private theorem extractLsb'_of_low {x : BitVec 64} {y : BitVec 25} (h : x.extractLsb' 0 25 = y) (a
    b : Nat)
    (hab : a + b ≤ 25) : x.extractLsb' a b = y.extractLsb' a b := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : a + j < 25 := by omega
  simp [hj, h1]

/-- **SysTrapEsr.** -/
theorem sysTrapPC_esr {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ t, AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) ∧
      (Release.Boundary.entryEsr t).extractLsb' 26 6 = BitVec.ofInt 6 ec ∧
      (ec = 24 →
        (let e := Release.Boundary.entryEsr t
         let w := Register.«__ThisInstr».get s.regs
         e.extractLsb' 20 2 = w.extractLsb' 19 2 ∧ e.extractLsb' 17 3 = w.extractLsb' 5 3 ∧
         e.extractLsb' 14 3 = w.extractLsb' 16 3 ∧ e.extractLsb' 10 4 = w.extractLsb' 12 4 ∧
         e.extractLsb' 5 5 = w.extractLsb' 0 5 ∧ e.extractLsb' 1 4 = w.extractLsb' 8 4 ∧
         e.extractLsb' 0 1 = w.extractLsb' 21 1)) := by

  have hExec := hE.1
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [show s.regs.__ThisInstrEnc = .__A64 from hE.2.1.2]; intro e; cases e
  obtain ⟨t,_,_,_,run,_,_,target,saved,_⟩ := sysTrapPC hE hT hEc
  have hUpper : el ≠ EL0 := by rcases hT with rfl | ⟨rfl, _⟩ <;> decide
  have hAvail : haveEL s.regs el = true := by
    rcases hT with rfl | ⟨rfl, hOn⟩
    · rfl
    · cases a : haveEL s.regs EL2
      · simp [el2Enabled, a] at hOn
      · exact a
  obtain ⟨_, before, ⟨rec, hNoPa, rfl, k0, k7, k24⟩, same, hRouted⟩ :=
    Decode.SysSyndrome.systemTrapClasses_handoffK el ec s hExec.1.user.el0 hUpper hAvail
      hExec.1.user.aarch64 hExec.1.user.aa64el0 hEc
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    rcases hT with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
    intro h2; rcases hT with h1 | ⟨_, hOn⟩
    · rw [h1] at h2; cases h2
    · exact hOn
  have hKindDisj : rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype =
      .Exception_AdvSIMDFPAccessTrap ∨
      rec.exceptype = .Exception_SystemRegisterTrap := by
    rcases hEc with h | h | h
    · exact Or.inl (k0 h)
    · exact Or.inr (Or.inl (k7 h))
    · exact Or.inr (Or.inr (k24 h).1)
  have hrep : reports rec = true := by
    rcases hKindDisj with hk | hk | hk <;> (simp only [reports, hk]; decide)
  have hnv : (rec.exceptype == .Exception_NV2DataAbort) = false := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; decide)

  have user := hExec.1.user
  have sync := hE.2.1.1
  have ctx := Decode.exceptionEntry_ctx_of_available s before same user
    (S4Proofs.HaltedOff.haltedAt_of_off hExec.1.off) sync.1.2.2.2.2.1 sync.2.1 el hUpper hAvail hEl2
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s before hExec.1.off same
  have take := hRouted.symm.trans run
  obtain ⟨q,_,hq,_,_,_,_,hesr,_⟩ :=
    ((IsaWitness.Std.Exception.Iesb.takeException_observed el rec s.regs._PC 0 before ctx
      quiet).2 _ t take).2
  have hentry : Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Release.Boundary.entryEsr
    rw [target]; rcases hLevels with rfl | rfl <;> rfl
  have feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts := inferInstance
  have ecFacts : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts := inferInstance
  have hlow : ecLower rec.exceptype = some ec.toNat := by
    rcases hEc with rfl | rfl | rfl
    · rw [k0 rfl]; rfl
    · rw [k7 rfl]; rfl
    · rw [(k24 rfl).1]; rfl
  have hbr : before.regs = s.regs := same.1
  have hlt : before.regs.PSTATE.EL.toNat < el.toNat := by
    rw [hbr, user.el0]; rcases hLevels with rfl | rfl <;> decide
  have hU : Query (UsingAArch32 ()) before false :=
    feat.usingAArch32_false before (by rw [hbr]; exact user.aarch64) (by rw [hbr]; simp
        [user.aa64el0])
  have hT : before.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hbr]; exact hEnc
  have hcl := ecFacts.exceptionClassLowerV2 rec.exceptype ec.toNat el before hlow hlt hU hT
  have hq11 := hq.2.2.2.2.2.2.2.2.2.2.1 hrep
  have hx : entryExc el rec q.nv2 = rec := by
    simp [entryExc, hnv]
  rw [hx] at hq11
  obtain ⟨t1, e1, -⟩ := hq11
  obtain ⟨t2, e2, -⟩ := hcl
  rw [e1] at e2

  have hec : q.ec = (ec.toNat : Int) := by
    injection e2 with eq
    exact congrArg Prod.fst eq
  have value := hentry.trans (hesr hrep)
  have hecq : q.ec = ec := by
    rw [hec]; rcases hEc with rfl | rfl | rfl <;> rfl
  refine ⟨t, run, target, saved, hentry, ?_, ?_⟩
  · rw [value, esrValue_extract_class, hecq]
  · intro h24
    have iss := (k24 h24).2
    have low : (Release.Boundary.entryEsr t).extractLsb' 0 25 = rec.syndrome := by
      rw [value, esrValue_extract_iss]
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := iss
    exact ⟨(extractLsb'_of_low low 20 2 (by omega)).trans i1, (extractLsb'_of_low low 17 3 (by
        omega)).trans i2,
      (extractLsb'_of_low low 14 3 (by omega)).trans i3, (extractLsb'_of_low low 10 4 (by
          omega)).trans i4,
      (extractLsb'_of_low low 5 5 (by omega)).trans i5, (extractLsb'_of_low low 1 4 (by
          omega)).trans i6,
      (extractLsb'_of_low low 0 1 (by omega)).trans i7⟩

end CertiFFI.Card.Execution.Release.Export.SysTrapPC
