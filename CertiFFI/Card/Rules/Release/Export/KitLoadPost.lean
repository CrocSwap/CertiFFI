/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost
public import CertiFFI.Card.Rules.Release.Export.KitLoadU

/-!
# `Release.Export.KitLoadPost`: single loads with base writeback, one instruction

Every form whose cases are the decode prefix, the optional branch-target
check and `LdstKit.loadProg l1 l2 dsz regsz sg Rn Rt off post true false tc`
(LDR, LDRB, LDRH, LDRS*, post-index and pre-index, with no writeback
overlap). After the prefix the program draws the access descriptor, reads
the base (`SP_EL0` for `Rn = 31`, after the SP alignment check, whose
fault is excluded by hypothesis), does ONE read of `dbytes dsz` bytes at
the base (post-index) or at base plus offset (pre-index), writes `Rt`,
writes the base back as base plus offset and runs the SPE tail. The read
call's outcome is a hypothesis, as in `KitLdpPost`. Only successful
execution is described.
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.KitLoad (bumps_run)
open IsaWitness.Release.Export.SvebM1b (run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitLoadPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.KitLoad (bumps_run)
set_option autoImplicit false

/-- The registers after `Rt := val`, the base writeback to `a` and the SPE
tail, from the post-read registers `r`. -/
def wbRegs (Rt Rn : BitVec 5) (val a : BitVec 64) (r : Regs) : Regs :=
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r
  let r3 := if Rn.toNat = 31 then { r2 with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

/-- The accessed address: the base for post-index, else base plus offset. -/
def accessAt (post : Bool) (base off : BitVec 64) : BitVec 64 :=
  if post then base else base + off

/-- The load program with writeback and no unknown base. -/
def loadWbProg (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (post tc : Bool) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.loadProg l1 l2 dsz regsz sg Rn Rt off post true false tc

theorem loadWb_run (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (post tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (accessAt post (baseVal Rn s.regs) off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc).run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) (baseVal Rn s.regs + off) t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump l1 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump l2 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  have e5 : s5.regs = s.regs := r5.trans e4
  have f5 : s5.mem = s.mem := m5.trans f4
  obtain ⟨v, t1, hc, hP⟩ := hcall s5 D e5 f5
  refine ⟨s5, v, t1, { t1 with regs := wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    regsz sg (Sail.BitVec.castWidth v)) (baseVal Rn s.regs + off) t1.regs }, e5, f5, hP, ?_,
    rfl, rfl⟩
  unfold loadWbProg IsaWitness.Forms.Impl.LdstKit.loadProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek, h5]
  have hbv : baseVal Rn s4.regs = baseVal Rn s.regs := by rw [e4]
  simp only [hbv]
  rw [run_call _ _ _ v t1 (by rw [e4]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [run_setRegs]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [wbRegs, hR, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [wbRegs, hR, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setX
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [wbRegs, hR, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [wbRegs, hR, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- A case program runs as `loadWb_run` from the post-prefix state, given
the branch-target check off there. -/
theorem loadWb_case_run (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool)
    (Rn Rt : BitVec 5) (off : BitVec 64) (post tc : Bool) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
      (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hsp : Rn.toNat = 31 →
      IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s.regs) = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set see s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read
        (accessAt post (baseVal Rn (Register.SEE.set see s.regs)) off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D
          (Register.SEE.set see s.regs)))).run st = .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = Register.SEE.set see s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) (baseVal Rn (Register.SEE.set see s.regs) + off) t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  obtain ⟨sb, hb, rb, mb⟩ := _root_.IsaWitness.Release.Export.KitLoad.bumps_run ks s'
  have rb' : sb.regs = Register.SEE.set see s.regs := rb
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
      (IsaWitness.Forms.Impl.EodCases.eodW b
        (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc))).run s =
      (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc).run sb := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    refine (hb _).trans ?_
    cases b
    · rfl
    · have hf : btiFault sb = false := by
        unfold btiFault at hbti ⊢
        rw [rb]
        exact hbti
      show (Prog.test btiFault _ _).run sb = _
      rw [run_test, hf]
      rfl
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    loadWb_run l1 l2 dsz regsz sg Rn Rt off post tc sb (fun h => by rw [rb']; exact hsp h)
      hpure P (fun st D e m => by
        rw [rb']
        exact hcall st D (e.trans rb') (m.trans mb))
  refine ⟨st, v, t1, t, est.trans rb', mst.trans mb, hP, hrun.trans ht, hm, ?_⟩
  rw [hr, rb']

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- An `.instr` cycle of any form whose cases at `x` are the decode
prefix, the optional branch-target check and `loadWbProg`: ONE read at
the base (post-index) or at base plus offset (pre-index), then `Rt`, the
base writeback and the SPE tail (`wbRegs`). -/
theorem loadWb_instr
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog real x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 →
        IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.read
          (accessAt post (baseVal Rn (Register.SEE.set see s0.regs)) off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc
            (Register.SEE.set see s0.regs)))).run st = .ok v t ∧ P v st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧ P v st t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) (baseVal Rn (Register.SEE.set see sExec.regs) + off)
        t1.regs ∧
      EndOfInstructionPost sMid t ∧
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
    have hsh := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon f D hdata w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
          (IsaWitness.Forms.Impl.EodCases.eodW b
            (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
        hshape d' hd' c' hc'
    obtain ⟨hb0, hsp0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, v, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        loadWb_case_run see ks l1 l2 dsz regsz sg Rn Rt off post tc _ (hsh d hd cs hcs) sExec
          hb0 hsp0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, v, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
        loadWb_case_run see ks l1 l2 dsz regsz sg Rn Rt off post tc _ (hsh d0 hd0 c0' hc0') sX
          hb0 hsp0 hpure P hc0
      rw [hok] at herr
      cases herr

/-- Every case of `ldrb` post-index with no writeback overlap. -/
theorem ldrbPost_shape (x : Forms.LoadStore.LdrbImmPost.Fields)
    (hov : Forms.LoadStore.LdrbImmPost.overlap x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdrbImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdrbImmPost.form.seeIndex [4474, 4475, 4476]
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg 4463 4464 8 32 false x.Rn x.Rt
          (Forms.LoadStore.LdrbImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrbImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrbImmPost.dsz,
      Forms.LoadStore.LdrbImmPost.regsz, loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrbImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrbImmPost.dsz,
      Forms.LoadStore.LdrbImmPost.regsz, loadWbProg]⟩
  · cases hc2

/-- Every case of `ldrh` post-index with no writeback overlap. -/
theorem ldrhPost_shape (x : Forms.LoadStore.LdrhImmPost.Fields)
    (hov : Forms.LoadStore.LdrhImmPost.overlap x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdrhImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdrhImmPost.form.seeIndex [4483, 4484, 4485]
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg 4463 4464 16 32 false x.Rn x.Rt
          (Forms.LoadStore.LdrhImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrhImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrhImmPost.dsz,
      Forms.LoadStore.LdrhImmPost.regsz, loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrhImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrhImmPost.dsz,
      Forms.LoadStore.LdrhImmPost.regsz, loadWbProg]⟩
  · cases hc2

/-- Every case of `ldrsb` post-index with no writeback overlap. The value is
sign-extended into `regsz` bits. -/
theorem ldrsbPost_shape (x : Forms.LoadStore.LdrsbImmPost.Fields)
    (hov : Forms.LoadStore.LdrsbImmPost.overlap x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdrsbImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdrsbImmPost.form.seeIndex [4492, 4493, 4494]
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg 4463 4464 8 (Forms.LoadStore.LdrsbImmPost.regsz x)
          true x.Rn x.Rt (Forms.LoadStore.LdrsbImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrsbImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrsbImmPost.dsz, loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrsbImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrsbImmPost.dsz, loadWbProg]⟩
  · cases hc2

/-- Every case of `ldrsh` post-index with no writeback overlap. The value is
sign-extended into `regsz` bits. -/
theorem ldrshPost_shape (x : Forms.LoadStore.LdrshImmPost.Fields)
    (hov : Forms.LoadStore.LdrshImmPost.overlap x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdrshImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdrshImmPost.form.seeIndex [4501, 4502, 4503]
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg 4463 4464 16 (Forms.LoadStore.LdrshImmPost.regsz x)
          true x.Rn x.Rt (Forms.LoadStore.LdrshImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrshImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrshImmPost.dsz, loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrshImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrshImmPost.dsz, loadWbProg]⟩
  · cases hc2

/-- Every case of `ldrsw` post-index with no writeback overlap. The value is
sign-extended into `regsz` bits. -/
theorem ldrswPost_shape (x : Forms.LoadStore.LdrswImmPost.Fields)
    (hov : Forms.LoadStore.LdrswImmPost.overlap x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdrswImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdrswImmPost.form.seeIndex [4510, 4511, 4512]
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg 4463 4464 32 (Forms.LoadStore.LdrswImmPost.regsz x)
          true x.Rn x.Rt (Forms.LoadStore.LdrswImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrswImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrswImmPost.dsz, loadWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdrswImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, hov, Forms.LoadStore.LdrswImmPost.dsz, loadWbProg]⟩
  · cases hc2

end CertiFFI.Card.Rules.Release.Export.KitLoadPost
end
