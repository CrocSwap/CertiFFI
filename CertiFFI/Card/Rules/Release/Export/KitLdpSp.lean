/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitLdpSp`: the signed-offset load pair with ANY base (D2034 Cards2 gap 2)

`SvebM1b.ldp_*` (`ldp Xt, Xt2, [Xn, #imm]`, base `Rn ≠ SP`) generalized to every base: `Rn = 31`
reads at `SP_EL0 + imm` (`KitLdpPost.baseVal`, `run_baseProg`) under "no SP alignment fault" in
`hreach`; the access descriptor's tag-check flag is the form's `tc x = (Rn ≠ 31)`.
`pairLoad_runB`, `ldp_case_runB`, `ldp_instrB`, `ldp_stepB`, `ldp_gprB` (the planned paired read at
`baseVal Rn + imm`, PC + 4, `Xt := lo`, `Xt2 := hi`). the example’s `ldp x?, x?, [sp, #imm]`.
-/

open IsaWitness.Release.Export.SvebM1b (PlannedReadPost run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
namespace CertiFFI.Card.Rules.Release.Export.KitLdpSp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export
set_option autoImplicit false

/-- `SvebM1b.pairLoad_run` for any base and tag-check flag. -/
theorem pairLoad_runB (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (tc : Bool)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false) (hlse :
        featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) true)).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off false false false false
          tc).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = pairRegs Rt Rt2 v t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  obtain ⟨s5', h5', r5', m5'⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s5 (fun h => by rw [e5]; exact hsp h)
  obtain ⟨v, t1, hc, hP⟩ := hcall s5' D (r5'.trans e5) (m5'.trans f5)
  obtain ⟨s6, h6, r6, m6⟩ := run_bump 739 t1
  obtain ⟨s7, h7, r7, m7⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s6
  obtain ⟨s8, h8, r8, m8⟩ := run_bump 667 s7
  have e8 : s8.regs = t1.regs := by rw [r8, r7, r6]
  have f8 : s8.mem = t1.mem := by rw [m8, m7, m6]
  refine ⟨s5', v, t1, { s8 with regs := pairRegs Rt Rt2 v t1.regs }, r5'.trans e5, m5'.trans f5,
    hP, ?_, f8, rfl⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
    rw [h1, h2, h3]
    unfold IsaWitness.Forms.Impl.Mem.accGPRProg
    rw [h4, h5]
    rw [run_peek]
    rw [h5', run_test]
    have hl : (featureAt s5'.regs .FEAT_LSE2 && !false) = true := by rw [r5', e5, hlse]; rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
    rw [run_call _ _ _ v t1 (by rw [e5]; exact hc)]
    unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
    rw [(h6 _), (h7 _), (h8 _), run_peek, e8]
    unfold IsaWitness.Forms.Impl.LdstKit.setPair IsaWitness.Forms.Impl.LdstKit.wbTail
        IsaWitness.Forms.Impl.LdstKit.speTail IsaWitness.Forms.Impl.LdstKit.setX
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_right_of_eq_false _ _
      (eq_false Bool.false_ne_true), run_setRegs, run_setRegs, run_test]
    dsimp only
    rw [← e8]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [pairRegs, e8] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [pairRegs, e8] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- **`ldp` case run.** From `s`, a case program of `ldp` at `x` runs as `pairLoad_runB` from the
post-prefix state (registers `SEE.set see s.regs`), given the branch-target check off there. -/
theorem ldp_case_runB (real : Type) [SailReal real] (x : Forms.LoadStore.LdpOffset.Fields)
    (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg
            x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
        Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc
            x) D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st =
        .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs ∧
      st.mem = s.mem ∧ P v st t1 ∧ p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = pairRegs x.Rt x.Rt2 v t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.LdpOffset.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x))).run s = (ldpProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  have hl' : featureAt s'.regs .FEAT_LSE2 = true := hlse
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ := pairLoad_runB x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpOffset.offset x) (Forms.LoadStore.LdpOffset.tc x) s' hsp hl' hpure P
    (fun st D e m => by
      have := hcall st D e m
      rw [← KitLdpPost.baseVal_see Forms.LoadStore.LdpOffset.form.seeIndex] at this
      exact this)
  refine ⟨st, v, t1, t, est, mst, hP, ?_, hm, hr⟩
  rw [hrun]
  exact ht

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- `SvebM1b.ldp_instr` for any base (`SP` for `Rn = 31`). -/
theorem ldp_instrB
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
          s0.regs + Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc
              x) D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)) true)).run st =
          .ok v t ∧ P v st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = pairRegs x.Rt x.Rt2 v t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.LdpOffset.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.LdpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
        (ldp_shape x hsf hne real) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, v, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        ldp_case_runB real x _ (hshape d hd cs hcs) sExec hb0 hsp0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, v, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
        ldp_case_runB real x _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr

/-- `SvebM1b.ldp_step` for any base. -/
theorem ldp_stepB
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
          s0.regs + Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc
              x) D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)) true)).run st =
          .ok v t ∧ P v st t)
    (hframe : ∀ v st t, P v st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (pairRegs x.Rt x.Rt2 v t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, v, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    ldp_instrB I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hne hpure P hreach endFp
      hend
  obtain ⟨hWpc, hWbt, hWel⟩ := pairRegs_frame x.Rt x.Rt2 v t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe v st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, st, t1, v, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc, hFbt, hFpc, est] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

/-- **`ldp_gprB`** (Cards2 gap 2): `SvebM1b.ldp_gpr` for ANY base (`SP` for `Rn = 31`): the planned
paired read at `baseVal Rn + imm`, PC + 4, `Xt := lo`, `Xt2 := hi`. -/
theorem ldp_gprB
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1)
    (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31) (lo hi : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
          s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem =
            s0.mem →
        PlannedReadPost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs + Forms.LoadStore.LdpOffset.offset x)
            (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs +
            Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc
              x) D (Register.SEE.set
              Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      PlannedReadPost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨hPv, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    ldp_stepB I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
          Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.LdpOffset.offset x =
            IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs + Forms.LoadStore.LdpOffset.offset x := by rw [e,
                KitLdpPost.baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        exact ⟨v, t, hrun, hva ▸ hpost, by rw [e]; exact hbe, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.LdpOffset.offset x =
      IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.LdpOffset.offset x := by
    rw [est, KitLdpPost.baseVal_see, KitLdpPost.baseVal_congr _ hg hspE]
  refine ⟨st, t1, v, hbase ▸ hPv, hmt, hpc, ?_⟩
  rw [gpr_of_endAgree ha, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) hRt hRt2, hPv.1, est, see_gpr, hg,
    hlo, hhi]

end CertiFFI.Card.Rules.Release.Export.KitLdpSp
end
