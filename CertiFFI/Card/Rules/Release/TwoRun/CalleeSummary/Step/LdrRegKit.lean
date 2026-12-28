/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegKitDefs
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.SingleFaultOrder
/-!
# `Step.LdrRegKit`: register-offset single loads, one instruction (D2436; kit L3.1R)

`KitLoad.loadU_*` for `regLoadProg dsz regsz sg Rn Rt Rm ext sh` (`LDR X/W [Rn, Rm{, ext #sh}]`,
`ModelIface/Decode/FormsStep/LoadStoreReg`), base `Rn ≠ SP`: after the decode prefix, the
`regDecode` site bumps and the end-of-decode branch-target check (`EodCases.eodW`), `X[Rm]` is read,
extended and shifted (`regValue ext sh`, after the `extendSites` bumps), then ONE read of
`dbytes dsz` bytes at `X[Rn] + regValue ext sh X[Rm]`, then `Rt` gets `loadVal` and the SPE tail
(`KitLoad.loadRegs`), as `loadU_run`. Generic in the form: the read call's outcome and the value
binding `P` are hypotheses.
-/

open IsaWitness.Release.Export.KitLoad (loadRegs)
open IsaWitness.Release.Export.SvebM1b (case_transfer run_call)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open IsaWitness.Release.Export.KitLoad (bumps_run)
open IsaWitness.Release.Export.SvebM1b (run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.KitLoad IsaWitness.Release.Export.SvebM1b
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false

/-- **`regLoadProg` run** (base `Rn ≠ SP`): read `X[Rm]`, the one read at `X[Rn] + regOff`, then
`Rt` and the SPE tail. -/
theorem regLoad_run (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType)
    (sh : Nat) (hRn : Rn.toNat ≠ 31) (s : State)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs +
          regOff Rm ext sh s.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (regLoadProg dsz regsz sg Rn Rt Rm ext sh).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs := by
  obtain ⟨s0, h0, r0, m0⟩ := _root_.IsaWitness.Release.Export.KitLoad.bumps_run IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites s
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4546 s0
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4547 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1, r0]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1, m0]
  obtain ⟨v, t1, hc, hP⟩ := hcall s4 D e4 f4
  refine ⟨s4, v, t1, { t1 with regs := loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    regsz sg (Sail.BitVec.castWidth v)) t1.regs }, e4, f4, hP, ?_, rfl, rfl⟩
  unfold regLoadProg
  rw [run_peek, h0]
  unfold loadProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false hRn), run_peek]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [run_call _ _ _ v t1 (by rw [e4]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.speTail
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [run_setRegs, run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [loadRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [loadRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

variable {F : Type}

theorem regCaseProg_cases (Dp : Bool → F → Prog) (see : Int) (ks : List Nat) (real : Type)
    [SailReal real] (x : F) :
    ∀ c ∈ IsaWitness.Forms.Impl.EodCases.cases Dp see ks,
      RegCaseProg Dp see ks x (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, rfl⟩
  · cases hc2

/-- **`regLoad` case run.** A case program runs as `regLoad_run` from the post-prefix state. -/
theorem regLoad_case_run (Dp : Bool → F → Prog) (see : Int) (ks ks' : List Nat) (x : F)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = regDecode true b ks' (regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31) (p : Prog) (hp : RegCaseProg Dp see ks x p) (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs +
          regOff Rm ext sh s.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
            (Register.SEE.set see s.regs)))).run st = .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = Register.SEE.set see s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs := by
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  obtain ⟨sb, hb, rb, mb⟩ := _root_.IsaWitness.Release.Export.KitLoad.bumps_run ks s'
  obtain ⟨sc, hc', rc, mc⟩ := _root_.IsaWitness.Release.Export.KitLoad.bumps_run ks' sb
  have rc' : sc.regs = Register.SEE.set see s.regs := rc.trans rb
  have hf : btiFault sc = false := by
    unfold btiFault at hbti ⊢
    rw [rc']
    exact hbti
  have hrun : p.run s = (regLoadProg dsz regsz sg Rn Rt Rm ext sh).run sc := by
    obtain ⟨b, rfl⟩ := hp
    unfold IsaWitness.Std.BtiStep.decodePrefix
    rw [run_setRegs, hD b]
    refine (hb _).trans ?_
    unfold regDecode
    simp only [↓reduceIte]
    refine (hc' _).trans ?_
    unfold IsaWitness.Forms.Impl.EodCases.eodW
    cases b
    · rfl
    · simp only [↓reduceIte]
      rw [run_test, hf]
      rfl
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    regLoad_run dsz regsz sg Rn Rt Rm ext sh hRn sc hpure P (fun st Dc e m => by
      rw [rc']
      exact hcall st Dc (e.trans rc') (m.trans (mc.trans mb)))
  exact ⟨st, v, t1, t, est.trans rc', mst.trans (mc.trans mb), hP, hrun.trans ht, hm, hr⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3.1R `regLoad_instr`**: an `.instr` cycle of ANY form whose cases are
`EodCases.cases Dp see ks` with `Dp b x = regDecode true b ks' (regLoadProg ..)` (LDR X/W
register offset), base `Rn ≠ SP`: ONE read of `dbytes dsz` bytes at `X[Rn] + regOff`, then `Rt`
gets `loadVal`. -/
theorem regLoad_instr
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
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = regDecode true b ks' (regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs +
          regOff Rm ext sh s0.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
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
      sMid.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs ∧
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
      projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon f D hdata w' hcf x hx
        (RegCaseProg Dp see ks x) (hc ▸ regCaseProg_cases Dp see ks real x) d' hd' c' hc'
    obtain ⟨hb0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, v, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        regLoad_case_run Dp see ks ks' x dsz regsz sg Rn Rt Rm ext sh hD hRn _ (hshape d hd cs hcs)
          sExec hb0
          hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, v, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
        regLoad_case_run Dp see ks ks' x dsz regsz sg Rn Rt Rm ext sh hD hRn _
          (hshape d0 hd0 c0' hc0') sX hb0
          hpure P hc0
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
end
