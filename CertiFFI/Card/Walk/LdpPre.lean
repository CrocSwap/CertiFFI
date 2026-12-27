/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.LdpPost
import IsaWitness.Release.Export.UserSveReached

/-! The cycle of a 64-bit `LDP Xt, Xt2, [Xn|SP, #imm]!`. These are the proofs of the post-index form in `KitLdpPost`,
`CardMemArm`, `LineCert`, `Site` and `LdpPost`, with the read at the base plus the offset. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost canon_eq_full reachFetchHyp reach_regs run_bump run_choose run_peek run_setRegs run_skip run_test site_mem site_view)
@[expose] public noncomputable section

section
open IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std
open IsaWitness.Forms.Impl
set_option autoImplicit false
/-- The `LdpPre` program at the fields `x` (64-bit, no overlap): `pairLoadProg` pre-index with
writeback. -/
def ldpPreProg (x : Forms.LoadStore.LdpPre.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpPre.offset x) false true false false (Forms.LoadStore.LdpPre.tc x)
end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end

section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false
theorem preLoad_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (baseVal Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs) true)).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off false true false false
          true).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = postRegs Rt Rt2 Rn (baseVal Rn s.regs + off) v t1.regs
          := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  obtain ⟨s6, h6, r6, m6⟩ := run_baseProg Rn s5 (fun h => by rw [e5]; exact hsp h)
  have e6 : s6.regs = s.regs := r6.trans e5
  have f6 : s6.mem = s.mem := m6.trans f5
  obtain ⟨v, t1, hc, hP⟩ := hcall s6 D e6 f6
  obtain ⟨s7, h7, r7, m7⟩ := run_bump 739 t1
  obtain ⟨s8, h8, r8, m8⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s7
  obtain ⟨s9, h9, r9, m9⟩ := run_bump 667 s8
  have e9 : s9.regs = t1.regs := by rw [r9, r8, r7]
  have f9 : s9.mem = t1.mem := by rw [m9, m8, m7]
  refine ⟨s6, v, t1, { s9 with regs := postRegs Rt Rt2 Rn (baseVal Rn s.regs + off) v t1.regs },
    e6, f6, hP, ?_, f9, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
  rw [h1, h2, h3]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4, h5, run_peek, h6, run_test]
  have hl : (featureAt s6.regs .FEAT_LSE2 && !false) = true := by rw [e6, hlse]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
  have hbv : baseVal Rn s5.regs = baseVal Rn s.regs := by rw [e5]
  simp only [hbv]
  rw [run_call _ _ _ v t1 (by rw [e5]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
  rw [h7 _, h8 _, h9 _, run_peek, e9]
  unfold IsaWitness.Forms.Impl.LdstKit.setPair IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail
    IsaWitness.Forms.Impl.LdstKit.setX
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [run_setRegs, run_setRegs]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [postRegs, hR, ite_true, e9] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [postRegs, hR, ite_true, e9] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [postRegs, hR, ite_false, e9] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [postRegs, hR, ite_false, e9] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
/-- Every case of `ldp` pre-index (64-bit, no writeback overlap, `Xt ≠ Xt2`) is the decode prefix,
the optional branch-target check, then `ldpPreProg`. -/
theorem ldpPre_shape (x : Forms.LoadStore.LdpPre.Fields) (hsf : x.sf = 1#1)
    (hwb : Forms.LoadStore.LdpPre.ovWB x = false) (hne : Forms.LoadStore.LdpPre.ovLDP x = false)
    (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdpPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpPre.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPreProg x)) := by
  intro c hc
  have hd : Forms.LoadStore.LdpPre.dsz x = 64 := by simp [Forms.LoadStore.LdpPre.dsz, hsf]
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdpPre.D,
      IsaWitness.Forms.Impl.LdstKit.pairOverlapLD, IsaWitness.Forms.Impl.LdstKit.ldpOverlap, hwb,
      hne, hd, ldpPreProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdpPre.D,
      IsaWitness.Forms.Impl.LdstKit.pairOverlapLD, IsaWitness.Forms.Impl.LdstKit.ldpOverlap, hwb,
      hne, hd, ldpPreProg]⟩
  · cases hc2
/-- **`ldp` pre-index case run.** A case program runs as `preLoad_run` from the post-prefix
state, given the branch-target check off there. -/
theorem ldpPre_case_run (x : Forms.LoadStore.LdpPre.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpPre.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (ldpPreProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
      (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s.regs) + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s.regs)) true)).run st =
        .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s.regs ∧
      st.mem = s.mem ∧ P v st t1 ∧ p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = postRegs x.Rt x.Rt2 x.Rn (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s.regs) +
          Forms.LoadStore.LdpPre.offset x) v t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.LdpPre.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPreProg x))).run s = (ldpPreProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ := preLoad_run x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpPre.offset x) s' hsp hlse hpure P hcall
  exact ⟨st, v, t1, t, est, mst, hP, hrun.trans ht, hm, hr⟩
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
/-- **L3.4 `ldpPre_instr`**: an `.instr` cycle of `ldp Xt, Xt2, [Xn|SP, #imm]!` (pre-index,
64-bit, no writeback overlap, `Xt ≠ Xt2`): ONE paired read at the base plus the offset (`SP_EL0` for `Rn = 31`,
with the SP alignment check passing, `hsp`), then the pair writes, the base writeback to
`base + imm`, and the SPE tail (`postRegs`). -/
theorem ldpPre_instr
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpPre.form)
    (x : Forms.LoadStore.LdpPre.Fields) (hx : Forms.LoadStore.LdpPre.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : Forms.LoadStore.LdpPre.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs) + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs)) true)).run st =
          .ok v t ∧ P v st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = postRegs x.Rt x.Rt2 x.Rn (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.LdpPre.offset x) v t1.regs ∧ EndOfInstructionPost sMid t ∧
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
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.LdpPre.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.LdpPre.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPreProg x)))
        (ldpPre_shape x hsf hwb hne real) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, v, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        ldpPre_case_run x _ (hshape d hd cs hcs) sExec hb0 hsp0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, v, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
        ldpPre_case_run x _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr
end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end

section
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
/-- **One `ldp` pre-index step**: PC + 4, and `t` agrees with `postRegs` outside `endFp`. -/
theorem ldpPre_step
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpPre.form)
    (x : Forms.LoadStore.LdpPre.Fields) (hx : Forms.LoadStore.LdpPre.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : Forms.LoadStore.LdpPre.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.LdpPre.form.seeIndex s0.regs) + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
              Forms.LoadStore.LdpPre.form.seeIndex s0.regs))
            true)).run st = .ok v t ∧ P v st t)
    (hframe : ∀ v st t, P v st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (postRegs x.Rt x.Rt2 x.Rn (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.LdpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.LdpPre.offset x) v t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, v, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    ldpPre_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hwb hne hpure P hreach
      endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := postRegs_frame x.Rt x.Rt2 x.Rn (baseVal x.Rn (Register.SEE.set
      Forms.LoadStore.LdpPre.form.seeIndex sExec.regs) +
    Forms.LoadStore.LdpPre.offset x) v t1.regs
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
  have hb : Register.__BranchTaken.get (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex
      sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl
end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end

section
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.KitLoad
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
end CertiFFI.Card.Rules.Release.Export.KitLoad
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
/-- `ldpPre_gpr` with the cycle's low-half EL0 read frame (as `SvebM1b.ldp_gprR`). -/
theorem ldpPre_gprR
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
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpPre.form)
    (x : Forms.LoadStore.LdpPre.Fields) (hx : Forms.LoadStore.LdpPre.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : Forms.LoadStore.LdpPre.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31) (lo hi : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex
          s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (baseVal x.Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (baseVal x.Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
              Forms.LoadStore.LdpPre.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      PlannedReadPost st (baseVal x.Rn s.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat = 31 then
          (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
        else ((s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds
          x.Rn.toNat (baseVal x.Rn s.regs + Forms.LoadStore.LdpPre.offset x)) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then baseVal x.Rn s.regs +
          Forms.LoadStore.LdpPre.offset x
        else s.regs.SP_EL0) ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? s q := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, hPv, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    ldpPre_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hwb hne hpure
      (fun v st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? s q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) ∧
        PlannedReadPost st (baseVal x.Rn st.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        have hva : baseVal x.Rn st.regs = baseVal x.Rn s0.regs := by rw [e, baseVal_see]
        rw [baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hpost.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs) }
                st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hva ▸ hpost,
          by rw [e]; exact hbe, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.2.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, v, hbase ▸ hPv, hmt, hpc, ?_, ?_, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩
  · rw [gpr_of_endAgree ha, postRegs_gpr, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) hRt hRt2, hPv.1,
      est, see_gpr, hg, hlo, hhi, baseVal_see, baseVal_congr _ hg hspE]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, postRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]
end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end

section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLdpSp
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.KitStp
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.CardMemArm
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
  {real : Type} [SailReal real] {inv : InventoryWitnesses} {u : State}
  {canon : InventoryWitnesses} {c0 : Translate.Cfg} {acc : AccessDescriptor}
/-- **`ldp Xt, Xt2, [Xn|SP, #imm]!` arm** (64-bit, pre-index, no overlap): through
`KitLdpPost.ldpPre_case_run`; `postRegs` keeps `PSTATE`. -/
theorem ldpPreArm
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
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.LdpPre.form)
    (x : Forms.LoadStore.LdpPre.Fields) (hx : Forms.LoadStore.LdpPre.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : Forms.LoadStore.LdpPre.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.LdpPre.form.seeIndex s0.regs) + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
              Forms.LoadStore.LdpPre.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.LdpPre.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpPre.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPreProg x)))
      (ldpPre_shape x hsf hwb hne real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hreach sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, v, t1, t, est, -, hPv, hok, -, hr⟩ :=
      ldpPre_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun _ st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hr0 st D h1 h2)
          exact ⟨v, t, hrun, (hpost.1 : t.regs = st.regs)⟩)
    refine ⟨t, hok, ?_⟩
    rw [hr, postRegs_pstate, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr
end CertiFFI.Card.Rules.Release.Export.CardMemArm
end

section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option autoImplicit false
/-- The LDP pre-index site facts at `u` for `w = encode x` reading `lo`, `hi` at `baseVal Rn` plus the offset. -/
def siteLdpPre (w : BitVec 32) (x : Forms.LoadStore.LdpPre.Fields) (lo hi : BitVec 64) (u :
    State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs) }
        = false ∧
    (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.LdpPre.form.seeIndex s0.regs) = false) ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs) =
        false ∧
    (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      st.regs = Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs → st.mem = s0.mem →
      PlannedReadPost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
      v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
        Forms.LoadStore.LdpPre.form.seeIndex s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
            Forms.LoadStore.LdpPre.form.seeIndex s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true
end CertiFFI.Card.Rules.Release.Export.LineCert
end

section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl
namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false
section LdpStp
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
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
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)
variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
omit hCL hP hClean hDraws in
/-- **The LDP pre-index progress arm** (`CardMemArm.ldpPreArm`) from the site. -/
theorem armLdpPre
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.LdpPre.form)
    (x : Forms.LoadStore.LdpPre.Fields) (hx : Forms.LoadStore.LdpPre.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : Forms.LoadStore.LdpPre.ovLDP x = false) (lo hi : BitVec 64)
    (hs : siteLdpPre w x lo hi u) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  CertiFFI.Card.Rules.Release.Export.CardMemArm.ldpPreArm I hI hcanon hS4 H w hcf x hx hsf hwb hne
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, (hs s0 h).2.1, (hs s0 h).2.2.1, fun st D e m => by
      rw [KitLdpPost.baseVal_see]; exact (hs s0 h).2.2.2.2.2 st D e m⟩)
omit hP hClean hDraws in
/-- **An LDP pre-index site from its view facts** (as `siteLdp_of_view`): the 16 bytes at
`baseVal Rn` plus the offset (`SP_EL0` for `Rn = 31`, then 16-aligned) hold `lo`, `hi`. -/
theorem siteLdpPre_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (x : Forms.LoadStore.LdpPre.Fields) (lo hi : BitVec 64)
    (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : Walk.BranchOk u)
    (hspA : x.Rn.toNat = 31 →
      (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false)
    (hv : LdpView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs + Forms.LoadStore.LdpPre.offset x) lo hi u) :
    siteLdpPre w x lo hi u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  obtain ⟨sep, hb, hn, hlow⟩ := hv
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
    (st := { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex
      s0.regs) }) rfl rfl
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs :=
    KitLdpPost.baseVal_congr x.Rn hg hsp
  obtain ⟨-, -, -, hbe, hlse⟩ := site_mem Forms.LoadStore.LdpPre.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, hlse, hbe, ?_, ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set Forms.LoadStore.LdpPre.form.seeIndex s0.regs).SP_EL0 =
      s0.regs.SP_EL0 from rfl, hsp, hspA h31, Bool.and_false]
  · intro st t1 v hr hm hp
    rw [hbase] at hp
    exact ldp_value_of_view hCL hS4 H reach sep hb hr hm
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hp
  · intro st D hr hm
    rw [hbase]
    exact ldp_readReady hCL hS4 H reach sep hr hm (fun i hi => by rw [hb i hi]; rfl)
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hlow D
end LdpStp
end CertiFFI.Card.Rules.Release.Export.LineCert
end

section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false
section Load
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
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
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)
variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
/-- **The LDP pre-index step with its read frame** at index `k`, any base. -/
theorem ldpPreStepR (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.Fields)
    (lo hi : State → BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.encode x = words k)
    (hsf : x.sf = 1#1) (hwb : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.ovLDP x = false)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdpPre (words k) x (lo u) (hi u) u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat = 31 then
          (s.regs.gpr.setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds x.Rt2.toNat
            (hi (seeReset s))
        else ((s.regs.gpr.setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds
          x.Rt2.toNat (hi (seeReset s))).setIfInBounds x.Rn.toNat
          (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs
              + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x)) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x else s.regs.SP_EL0) ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg, hsp, hb⟩ :=
    KitLdpPost.ldpPre_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hwb hne
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 (lo (seeReset s))
      (hi (seeReset s)) (hsl _ hsite) hend sep hcfg
  exact ⟨hpc, hg, hsp, hb⟩
end Load
end CertiFFI.Card.Walk.Site
end

section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
namespace CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false
private theorem postState (d e n : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : ArmFull.Regs) :
    (KitLdpPost.postRegs d e n a v r).PSTATE = r.PSTATE := by
  have wx (d : BitVec 5) (y : BitVec 64) (q : ArmFull.Regs) :
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).PSTATE = q.PSTATE :=
    (KitL1.writeX64_kept d y q).1
  unfold KitLdpPost.postRegs
  dsimp only
  have finish (q : ArmFull.Regs) :
      (if ArmFull.Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q).PSTATE =
        q.PSTATE := by split <;> rfl
  rw [finish]
  split <;> simp only [wx]
section Pair
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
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
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)
variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
/-- **LDP pre-index keeps `V0`-`V31` and `ExtraKept`.** -/
theorem ldpPreKeep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.Fields)
    (lo hi : State → BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.encode x = words k)
    (hsf : x.sf = 1#1) (hwb : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.ovWB x = false)
    (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.ovLDP x = false)
    (hsl : ∀ u, Site k u → siteLdpPre (words k) x (lo u) (hi u) u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      ExtraKept s.regs t.regs ∧
      t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    KitLdpPost.ldpPre_step I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hwb hne
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = (seeReset s).regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, -, -, hc⟩ := hsl _ hsite s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        rw [KitLdpPost.baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := by rw [est] at hPs; exact hPs
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  have hk := postRegs_keep x.Rt x.Rt2 x.Rn (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.form.seeIndex sExec.regs) +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.offset x) v t1.regs
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, hPr, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpPre.form.seeIndex _) ?_
    rw [← est, ← hPr]
    exact extraKept_trans hk.2 hX
  · refine ⟨hU.2.2.1.trans ?_, hU.2.2.2.1.trans ?_, hU.2.2.2.2.1.trans ?_, hU.2.2.2.2.2.1.trans ?_⟩
    all_goals rw [postState, hPr, hPs] <;> rfl
end Pair
end CertiFFI.Card.Walk.Site
end

section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open Forms.LoadStore
open CertiFFI.Card.Walk.Site
structure LdpPreGuard (s : State) (w : BitVec 32) (x : LdpPre.Fields) (lo hi : BitVec 64) : Prop where
  cf : classifyForm w = some LdpPre.form
  enc : LdpPre.encode x = w
  sf : x.sf = 1#1
  wb : LdpPre.ovWB x = false
  ov : LdpPre.ovLDP x = false
  rt : x.Rt.toNat ≠ 31
  rt2 : x.Rt2.toNat ≠ 31
  nr : CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sp : x.Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  view : LineCert.LdpView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpPre.offset x) lo hi (seeReset s)
structure LdpPreResult (s t : State) (x : LdpPre.Fields) (lo hi : BitVec 64) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = if x.Rn.toNat = 31 then (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
    else ((s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds x.Rn.toNat (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpPre.offset x)
  sp : t.regs.SP_EL0 = if x.Rn.toNat = 31 then IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpPre.offset x else s.regs.SP_EL0
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q
theorem ldpPre {s : State} {pc : BitVec 64} {w : BitVec 32} {x : LdpPre.Fields}
    {lo hi : BitVec 64} (r : Ready s pc w) (g : LdpPreGuard s w x lo hi) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ LdpPreResult s t x lo hi := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have view : LineCert.LdpView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset s).regs + LdpPre.offset x) lo hi (seeReset s) := g.view
  have site := LineCert.siteLdpPre_of_view fullInventory IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr x lo hi w B.H g.bt g.sp view
  have arm := LineCert.armLdpPre (real := Rat) I₀ rfl fullInventory
    IsaWitness.Export.S4.s4_fetchInstr (fun _ _ h => h) H w g.cf x g.enc g.sf g.wb g.ov lo hi site
  obtain ⟨t, cyc⟩ := CertiFFI.Card.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteLdpPre w x lo hi) site
  obtain ⟨hp, hg, hsp, hf⟩ := ldpPreStepR I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteLdpPre w x lo hi)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean _ rfl) (CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x (fun _ => lo) (fun _ => hi) s t g.cf g.enc g.sf g.wb g.ov g.rt g.rt2
    (fun _ h => h) rd cyc g.view.1 cfg
  obtain ⟨hv, he, flags⟩ := ldpPreKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteLdpPre w x lo hi)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean _ rfl) (CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x (fun _ => lo) (fun _ => hi) s t g.cf g.enc g.sf g.wb g.ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hg, hsp, flags, hf⟩
end CertiFFI.Card.Walk
end

end
