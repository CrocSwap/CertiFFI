/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStpGpr
public import CertiFFI.Card.Rules.Release.Export.KitStpHalf
public import CertiFFI.Card.Rules.Release.Export.CardCycle
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitStpPost`: 64-bit `stp (post-index)` (`Forms.LoadStore.StpPost`)

Post-index twin of `KitStp` / `KitStpMem` / `KitStpGpr` / `CardMemArm.stpPreArm` using
`KitStore.writePCallHalf_post` (8-byte alignment, no `inQuantity16` needed): writes the 16-byte
pair at `baseVal x.Rn s.regs` and writes back `baseVal x.Rn s.regs + StpPost.offset x` to `x.Rn`
(`SP_EL0` when `x.Rn = 31`, GPR `x.Rn` otherwise).
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.ModelIface.Model IsaWitness.Std.Mem.Store
open CertiFFI.Card.Rules.Release.Export.KitStp
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Forms.Impl

namespace CertiFFI.Card.Rules.Release.Export.KitStpPost
set_option autoImplicit false
set_option linter.unusedVariables false

/-- The `StpPost` program at fields `x` (64-bit, post-index with writeback, no overlap). -/
def stpPostProg (x : Forms.LoadStore.StpPost.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpPost.offset x) true true false false (Forms.LoadStore.StpPost.tc x)

/-- **The post-index store-pair program run** (64-bit, `post = true, wb = true`, no overlap). -/
theorem pairStorePost_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal Rn s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D s.regs) true
        (stpData Rt Rt2 s.regs))).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 Rn Rt Rt2 off true true false false
          tc).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = stpRegs Rn true (baseVal Rn s.regs + off) t1.regs := by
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
  obtain ⟨s7, h7, r7, m7⟩ := run_bump 4459 s6
  obtain ⟨s8, h8, r8, m8⟩ := run_bump 739 s7
  obtain ⟨s9, h9, r9, m9⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s8
  obtain ⟨s10, h10, r10, m10⟩ := run_bump 667 s9
  have e10 : s10.regs = s.regs := by rw [r10, r9, r8, r7, e6]
  have f10 : s10.mem = s.mem := by rw [m10, m9, m8, m7, f6]
  obtain ⟨t1, hc, hP⟩ := hcall s10 D e10 f10
  refine ⟨s10, t1, { t1 with regs := stpRegs Rn true (baseVal Rn s.regs + off) t1.regs },
    e10, f10, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.pairStoreProg
  rw [h1, h2, h3]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4, h5, run_peek, h6]
  unfold IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  rw [run_peek, run_peek, run_test]
  have hl : featureAt s6.regs .FEAT_LSE2 = true := by rw [e6, hlse]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hl), h7]
  unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
  rw [h8 _, h9 _, h10 _, run_peek]
  have hbv : baseVal Rn s5.regs = baseVal Rn s.regs := by rw [e5]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, hbv]
  rw [run_call _ _ _ () t1 (by rw [e10, e6, e5]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail IsaWitness.Forms.Impl.LdstKit.setBase
    IsaWitness.Forms.Impl.LdstKit.speTail IsaWitness.Forms.Impl.LdstKit.setX
  simp only [ite_true, Bool.false_eq_true, ite_false]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [stpRegs, hR, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [stpRegs, hR, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [stpRegs, hR, ite_false, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [stpRegs, hR, ite_false, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Every case of `stp (post-index)` (64-bit, no writeback overlap) is the decode prefix,
the optional branch-target check, then `stpPostProg`. -/
theorem stpPost_shape (x : Forms.LoadStore.StpPost.Fields) (hsf : x.sf = 1#1)
    (hov : Forms.LoadStore.StpPost.ovST x = false)
    (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.StpPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPost.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (stpPostProg x)) := by
  intro c hc
  have hd : Forms.LoadStore.StpPost.dsz x = 64 := by simp [Forms.LoadStore.StpPost.dsz, hsf]
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StpPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, hd, stpPostProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StpPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, hd, stpPostProg]⟩
  · cases hc2

/-- **`stp (post-index)` case run.** -/
theorem stpPost_case_run (x : Forms.LoadStore.StpPost.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPost.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (stpPostProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
      (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
          (Forms.LoadStore.StpPost.tc x) D
          (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs)) true
        (stpData x.Rt x.Rt2
          (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs)))).run st =
        .ok () t ∧ P st t) :
    ∃ st t1 t,
      st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs ∧
      st.mem = s.mem ∧ P st t1 ∧ p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs) +
          Forms.LoadStore.StpPost.offset x) t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s.regs }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.StpPost.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (stpPostProg x))).run s =
      (stpPostProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  obtain ⟨st, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    pairStorePost_run x.Rn x.Rt x.Rt2 (Forms.LoadStore.StpPost.offset x)
      (Forms.LoadStore.StpPost.tc x) s' hsp hlse hpure P hcall
  exact ⟨st, t1, t, est, mst, hP, hrun.trans ht, hm, hr⟩

section Cycles
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **The `stpPost` instruction cycle.** -/
theorem stpPost_instr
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPost.form)
    (x : Forms.LoadStore.StpPost.Fields) (hx : Forms.LoadStore.StpPost.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPost.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPost.tc x) D
            (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs)) true
          (stpData x.Rt x.Rt2
            (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs)))).run st =
          .ok () t ∧ P st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPost.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sX = projRegs s :=
      congrArg UserRegsSve.toUserRegs (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) hre).2.2.2.2.2.2.2.2
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.StpPost.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.StpPost.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (stpPostProg x)))
        (stpPost_shape x hsf hov real) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, hc0⟩ := hreach sX hreach0
    have hform0 := hform
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, t1, t', est, mst, hPv, hok, hm, hr⟩ :=
        stpPost_case_run x _ (hshape d hd cs hcs) sExec hb0 hsp0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, sMid, hreach0, hproj, est, mst, hPv, hm, hr, hendp,
        hend sExec sExec sMid d cs hform0 hreach0 hok⟩
    · obtain ⟨_, _, _, _, _, _, hok, _, _⟩ :=
        stpPost_case_run x _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr

/-- **The `stpPost` progress arm** (8-byte alignment via `KitStore.writePCallHalf_post`). -/
theorem stpPostArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (_hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpPost.form)
    (x : Forms.LoadStore.StpPost.Fields) (hx : Forms.LoadStore.StpPost.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPost.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs) }
          = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpPost.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPost.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.StpPost.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPost.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (stpPostProg x)))
      (stpPost_shape x hsf hov real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      stpPost_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal2⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := KitStore.writePCallHalf_post hW rfl rfl hal2
            (stpData x.Rt x.Rt2 st.regs)
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (stpRegs_frame _ _ _ _).2.2, hPv, est]
    exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).2.2.2.1.1.1.1.user.el0
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **One `stpPost` step**: PC + 4, and `t` agrees with `stpRegs` outside `endFp`. -/
theorem stpPost_step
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPost.form)
    (x : Forms.LoadStore.StpPost.Fields) (hx : Forms.LoadStore.StpPost.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPost.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpPost.form.seeIndex s0.regs → st.mem = s0.mem →
        ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPost.tc x) D
            (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs)) true
          (stpData x.Rt x.Rt2
            (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs)))).run st =
          .ok () t ∧ P st t)
    (hframe : ∀ st t, P st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set
          Forms.LoadStore.StpPost.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (stpRegs x.Rn true (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.StpPost.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPost.offset x) t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, hreach0, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    stpPost_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure P hreach
      endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := stpRegs_frame x.Rn true (baseVal x.Rn (Register.SEE.set
      Forms.LoadStore.StpPost.form.seeIndex sExec.regs) +
    Forms.LoadStore.StpPost.offset x) t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  have hbt : Register.__BranchTaken.get sExec.regs = false :=
    (IsaWitness.Std.SveV1.reachedPc (reachFetchHyp H) hreach0.choose_spec.choose_spec).2
  refine ⟨sExec, st, t1, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  rw [he.pcAdvance, hm, hWbt, hFbt, est]
  have hbt' : Register.__BranchTaken.get (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex sExec.regs) = false := hbt
  rw [hbt']; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hWpc, hFpc, est]
  exact congrArg (· + 4#64) hpc

/-- **One `stpPost` GPR/SP/memory step** (8-byte alignment via `KitStore.writePCallHalf_post`). -/
theorem stpPost_gpr
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPost.form)
    (x : Forms.LoadStore.StpPost.Fields) (hx : Forms.LoadStore.StpPost.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPost.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex
          s0.regs) = false ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPost.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State),
      KitMem.PlannedWritePost st (baseVal x.Rn s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat ≠ 31 then
        s.regs.gpr.setIfInBounds x.Rn.toNat (baseVal x.Rn s.regs + Forms.LoadStore.StpPost.offset x)
        else s.regs.gpr) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
        baseVal x.Rn s.regs + Forms.LoadStore.StpPost.offset x else s.regs.SP_EL0) := by
  obtain ⟨sExec, st, t1, hp, est, mst, ⟨hPv, hbe⟩, hmt, hpc, ha⟩ :=
    stpPost_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hov hpure
      (fun st t => KitMem.PlannedWritePost st (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hc⟩ := hready s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        obtain ⟨hW, hal2⟩ := hc st D e m
        obtain ⟨t', hrun, hpost⟩ := KitStore.writePCallHalf_post hW rfl rfl hal2 _
        refine ⟨t', ?_, hpost, by rw [e]; exact hbe⟩
        rw [← e]
        exact hrun)
      (fun st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsg : st.regs.gpr = s.regs.gpr := by rw [est, see_gpr, hg]
  have hdata : stpData x.Rt x.Rt2 st.regs = stpLE
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs) := by
    rw [stpData_le _ _ _ hbe, CertiFFI.Card.Rules.Release.Export.KitStore.storeData_congr 64 x.Rt hsg,
        CertiFFI.Card.Rules.Release.Export.KitStore.storeData_congr 64 x.Rt2 hsg]
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, hbase ▸ hdata ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, stpRegs_gpr, hPv.1, est, see_gpr, hg, baseVal_see,
      baseVal_congr _ hg hspE]
    simp only [true_and]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, stpRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]
    simp only [true_and]

/-- **The `stpPost` memory post** (8-byte alignment via `KitStore.writePCallHalf_post`). -/
theorem stpPost_mem
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPost.form)
    (x : Forms.LoadStore.StpPost.Fields) (hx : Forms.LoadStore.StpPost.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPost.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPost.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      KitMem.PlannedWritePost st (baseVal x.Rn st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPost.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPost.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpPost_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := KitStore.writePCallHalf_post hW rfl rfl hal2 _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

end Cycles
end CertiFFI.Card.Rules.Release.Export.KitStpPost
