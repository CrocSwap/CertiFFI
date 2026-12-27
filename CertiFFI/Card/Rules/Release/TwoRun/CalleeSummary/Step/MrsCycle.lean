/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycleDefs
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KeyedSys
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs
import IsaWitness.Release.Export.UserSveReached
/-!
# `Release.TwoRun.CalleeSummary.Step.MrsCycle`: `mrs Xt, tpidr_el0` under a user cycle (D2309 B2)

`mrsTpidr_gpr`: for an `.instr` cycle `InstrCycle s t` from EL0 whose fetched word is
`mrs Xt, tpidr_el0` (`Mrs.encode (tpidrFields rt)`), with the branch-target check off, TME off and
the EL2 fine-grained read trap off at `s` (`FgtTpidrOff`): the next PC is `PC + 4`, the GPR file
is `s`'s with `X[rt] := TPIDR_EL0` of `s`, and memory is the executing state's. As
`KitBranchStep.b_gpr_K`: the MRS case programs have `BtiShape` (`mrs_shape`), run as the keyed read
(`KeyedSys.mrsBody_run`), whose result is `Step.tpidrRead_run`. The decode equation of MRS is the
`MissingSysValid` instance argument (an existing OPEN class of the inventory), not a new premise.
-/
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.System.Missing11 IsaWitness.Release.KeyedSys
open IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open ArmFull.Functions IsaWitness.Std.Regime

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem mrs_shape (x : Mrs.Fields) (real : Type) [SailReal real] :
    ∀ c ∈ Mrs.data.cases, BtiShape Mrs.form.seeIndex [] (Mrs.body false x) (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, rfl⟩
  · cases hc2

theorem classify_tpidr (rt : BitVec 5) :
    classifyWord (Mrs.encode (tpidrFields rt)) = some (.read .tpidr_el0 rt) := by
  rw [classify_mrs]
  exact (select_spec ..).mpr ⟨.tpidr_el0,
      (by decide : UserSysReg.tpidr_el0.key = pack 1#1 3#3 13#4 0#4 2#3), Or.inl rfl, rfl⟩

theorem mrsTpidr_body_run (rt : BitVec 5) :
    (Mrs.body false (tpidrFields rt)).run =
      (Prog.call (fun _ => Call.userSys (.read .tpidr_el0 rt)) (fun _ => .done)).run := by
  rw [← mrsBody_run]
  unfold mrsBody
  rw [classify_tpidr]
  rfl

theorem fgt_congr {r r' : Regs} (hF : r.FeatureImpl = r'.FeatureImpl)
    (hS : r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3)
    (hH : Register.HCR_EL2.get r = Register.HCR_EL2.get r') (h : FgtTpidrOff r) :
    FgtTpidrOff r' := by
  have hE : IsaWitness.Std.SimdAccess.el2At r = IsaWitness.Std.SimdAccess.el2At r' := by
    unfold IsaWitness.Std.SimdAccess.el2At IsaWitness.Std.SimdAccess.hasEL2
      IsaWitness.Std.SimdAccess.hasEL3 IsaWitness.Std.SimdAccess.nonSecure
      IsaWitness.Std.SimdAccess.secureEL2 IsaWitness.Std.SimdAccess.secureEL2Allowed featureAt
    simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]
  unfold FgtTpidrOff at *
  rw [← hE, ← hH]
  exact h

theorem mrsLocs_disjoint :
    ∀ l ∈ mrsLocs, ∀ w ∈ InstrFrame.prefixFp ++ InstrFrame.fetchFp ++
      IsaWitness.ModelIface.Step.S3ExecChain.userMidFp, w.overlaps l = false := by
  decide

/-- **`mrs Xt, tpidr_el0` under a user cycle.** The next PC is `PC + 4`; the GPR file is the start
state's with `X[rt] := TPIDR_EL0` (of the start state); memory is the executing state's. -/
theorem mrsTpidr_gpr {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Mrs.form)
    (rt : BitVec 5) (hx : Mrs.encode (tpidrFields rt) = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Mrs.form.seeIndex s0.regs → btiFault s' = false)
    (hFgt : FgtTpidrOff s.regs)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr.setIfInBounds rt.toNat (Register.TPIDR_EL0.get s.regs) ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Mrs.data rfl w' hcf (tpidrFields rt) hx
        (BtiShape Mrs.form.seeIndex [] (Mrs.body false (tpidrFields rt)))
        (mrs_shape (tpidrFields rt) real) d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hFH := reachFetchHyp H
    have hInv := (IsaWitness.Std.SveV1.sveFetchFrame hFH hre H.memCfg).2.2.2
    have hAg := IsaWitness.Std.Cycle.InstrFrame.reachExec_agree mrsLocs_disjoint hS4 hFH hre
    have hF : s.regs.FeatureImpl = sX.regs.FeatureImpl := by
      have := congrArg (fun q : Regs => q.FeatureImpl) (hAg (.field .FeatureImpl) (by decide))
      simpa [Loc.copy] using this
    have hS : s.regs.bank_BitVec_64 .SCR_EL3 = sX.regs.bank_BitVec_64 .SCR_EL3 := by
      have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
        (hAg (.bBitVec_64 .SCR_EL3) (by decide))
      simpa [Loc.copy] using this
    have hH : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get sX.regs := by
      have := congrArg (fun q : Regs => q.bank_BitVec_64 .HCR_EL2)
        (hAg (.bBitVec_64 .HCR_EL2) (by decide))
      simpa [Loc.copy, Register.HCR_EL2, Regs.ref_BitVec_64] using this
    have hT : Register.TPIDR_EL0.get s.regs = Register.TPIDR_EL0.get sX.regs := by
      have := congrArg (fun q : Regs => q.bank_BitVec_64 .TPIDR_EL0)
        (hAg (.bBitVec_64 .TPIDR_EL0) (by decide))
      simpa [Loc.copy, Register.TPIDR_EL0, Regs.ref_BitVec_64] using this
    obtain ⟨hpcX, hbtX⟩ := IsaWitness.Std.SveV1.reachedPc hFH hre
    have hgX := (reach_regs hS4 H hre).1
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
          t1.regs.gpr = sX.regs.gpr.setIfInBounds rt.toNat (Register.TPIDR_EL0.get sX.regs) ∧
          t1.regs._PC = sX.regs._PC ∧ t1.regs.__BranchTaken = sX.regs.__BranchTaken ∧
          t1.mem = sX.mem := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hTme : featureAt s'.regs .FEAT_TME = false := by rw [e']; exact hInv.1.1.2.1.1.2.1
      have hel : s'.regs.PSTATE.EL = EL0 := by rw [e']; exact hInv.1.1.1.1.user.el0
      have h32 : noAArch32Above s'.regs := by rw [e']; exact hInv.1.1.1.1.user.noAArch32Above
      have h64 : featureAt s'.regs .FEAT_AA64EL0 = true := by
        rw [e']; exact hInv.1.1.1.1.user.aa64el0
      have hFg : FgtTpidrOff s'.regs := fgt_congr (by rw [e']; exact hF)
        (by rw [e']; exact hS) (by rw [e']; exact hH) hFgt
      obtain ⟨u', hu, hr', hm'⟩ := tpidrRead_run rt s' hTme hel h32 h64 hFg
      refine ⟨u', ?_, ?_, ?_, ?_, hm'.trans m'⟩
      · rw [hrun, mrsTpidr_body_run, SvebM1b.run_call _ _ s' () u' hu]
        rfl
      · rw [hr', e']; rfl
      · rw [hr', e']; rfl
      · rw [hr', e']; rfl
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hg1, hpc1, hbt1, hm1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      refine ⟨?_, ?_, sExec, hreach0, hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance]
        have hb : Register.__BranchTaken.get sMid.regs = false := hbt1.trans hbtX
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hpc1, hpcX]
      · rw [gpr_of_endAgree (hend' hok), hg1, hgX, hT]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
