/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostDefs
public import CertiFFI.Card.Rules.Release.Export.SvebLdpStep

/-!
# `Release.Export.KitLdpPost`: the 64-bit post-index load pair, one instruction (D1999; kit L3.4)

`ldp Xt, Xt2, [Xn|SP], #imm` (`LdpPost`, `sf = 1`, no writeback overlap `ovWB`, `Xt ≠ Xt2`,
`FEAT_LSE2`): after the decode prefix and the branch-target check, the program draws the access
descriptor, reads the base (`SP_EL0` for `Rn = 31`, after the SP alignment check `spCheckProg`,
whose fault is excluded by hypothesis: reviewer-3 S4/L4), does ONE paired 16-byte read AT THE BASE
(post-index), writes `Xt` and `Xt2` from its halves, writes the base back as `base + imm`
(`setBase`), and runs the SPE tail (`postRegs`). As `SvebLdpStep.ldp_instr`: the read call's
outcome is a hypothesis.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

theorem run_baseProg (Rn : BitVec 5) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false) : ∃ s',
    (∀ k, (IsaWitness.Forms.Impl.LdstKit.baseProg Rn k).run s = (k (baseVal Rn s.regs)).run s') ∧
      s'.regs = s.regs ∧ s'.mem = s.mem := by
  by_cases h : Rn.toNat = 31
  · obtain ⟨s1, h1, r1, m1⟩ := run_bump 1352 s
    obtain ⟨s2, h2, r2, m2⟩ :=
      run_skip (fun r => IsaWitness.Forms.Impl.LdstKit.regime0Sites r ++ [667]) s1
    have e2 : s2.regs = s.regs := r2.trans r1
    refine ⟨s2, fun k => ?_, e2, m2.trans m1⟩
    have hb : IsaWitness.Forms.Impl.LdstKit.spBad s2.regs = false := by rw [e2]; exact hsp h
    unfold IsaWitness.Forms.Impl.LdstKit.baseProg IsaWitness.Forms.Impl.LdstKit.spCheckProg
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, run_test, hb]
    simp only [Bool.false_eq_true, ite_false]
    rw [run_peek, e2]
    simp only [baseVal, h, ite_true]
  · refine ⟨s, fun k => ?_, rfl, rfl⟩
    unfold IsaWitness.Forms.Impl.LdstKit.baseProg
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), run_peek]
    simp only [baseVal, h, ite_false]

/-- The registers after the pair writes, the base writeback to `a` and the SPE tail, from the
post-read registers `r`. -/
def postRegs (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) : Regs :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves 64 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
      (Sail.BitVec.castWidth v)
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2
      (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt (IsaWitness.Forms.Impl.LdstKit.pval false
        h.1) r)
  let r3 := if Rn.toNat = 31 then { r2 with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

theorem postLoad_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (baseVal Rn s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs) true)).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off true true false false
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
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, hbv]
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

/-- The `LdpPost` program at the fields `x` (64-bit, no overlap): `pairLoadProg` post-index with
writeback. -/
def ldpPostProg (x : Forms.LoadStore.LdpPost.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpPost.offset x) true true false false (Forms.LoadStore.LdpPost.tc x)

/-- Every case of `ldp` post-index (64-bit, no writeback overlap, `Xt ≠ Xt2`) is the decode prefix,
the optional branch-target check, then `ldpPostProg`. -/
theorem ldpPost_shape (x : Forms.LoadStore.LdpPost.Fields) (hsf : x.sf = 1#1)
    (hwb : Forms.LoadStore.LdpPost.ovWB x = false) (hne : Forms.LoadStore.LdpPost.ovLDP x = false)
    (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdpPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpPost.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPostProg x)) := by
  intro c hc
  have hd : Forms.LoadStore.LdpPost.dsz x = 64 := by simp [Forms.LoadStore.LdpPost.dsz, hsf]
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdpPost.D,
      IsaWitness.Forms.Impl.LdstKit.pairOverlapLD, IsaWitness.Forms.Impl.LdstKit.ldpOverlap, hwb,
      hne, hd, ldpPostProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdpPost.D,
      IsaWitness.Forms.Impl.LdstKit.pairOverlapLD, IsaWitness.Forms.Impl.LdstKit.ldpOverlap, hwb,
      hne, hd, ldpPostProg]⟩
  · cases hc2

/-- **`ldp` post-index case run.** A case program runs as `postLoad_run` from the post-prefix
state, given the branch-target check off there. -/
theorem ldpPost_case_run (x : Forms.LoadStore.LdpPost.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpPost.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (ldpPostProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
      (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s.regs)) true)).run st =
        .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s.regs ∧
      st.mem = s.mem ∧ P v st t1 ∧ p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = postRegs x.Rt x.Rt2 x.Rn (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s.regs) +
          Forms.LoadStore.LdpPost.offset x) v t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.LdpPost.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPostProg x))).run s = (ldpPostProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ := postLoad_run x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpPost.offset x) s' hsp hlse hpure P hcall
  exact ⟨st, v, t1, t, est, mst, hP, hrun.trans ht, hm, hr⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3.4 `ldpPost_instr`**: an `.instr` cycle of `ldp Xt, Xt2, [Xn|SP], #imm` (post-index,
64-bit, no writeback overlap, `Xt ≠ Xt2`): ONE paired read at the base (`SP_EL0` for `Rn = 31`,
with the SP alignment check passing, `hsp`), then the pair writes, the base writeback to
`base + imm`, and the SPE tail (`postRegs`). -/
theorem ldpPost_instr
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpPost.form)
    (x : Forms.LoadStore.LdpPost.Fields) (hx : Forms.LoadStore.LdpPost.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : Forms.LoadStore.LdpPost.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs)) true)).run st =
          .ok v t ∧ P v st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = postRegs x.Rt x.Rt2 x.Rn (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex sExec.regs) +
          Forms.LoadStore.LdpPost.offset x) v t1.regs ∧ EndOfInstructionPost sMid t ∧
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
      CertiFFI.Card.Execution.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.LdpPost.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.LdpPost.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPostProg x)))
        (ldpPost_shape x hsf hwb hne real) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, v, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        ldpPost_case_run x _ (hshape d hd cs hcs) sExec hb0 hsp0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, v, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
        ldpPost_case_run x _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end
