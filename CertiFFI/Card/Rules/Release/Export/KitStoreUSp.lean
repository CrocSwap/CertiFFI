/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStoreUGpr
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitStoreUSp`: unsigned-offset single stores with ANY base (D2034 Cards2 gap 1)

`KitStore.storeU_*` (base `Rn ≠ SP`) generalized to every base: `Rn = 31` writes at `SP_EL0 + off`
(`KitLdpPost.baseVal`, `run_baseProg`) under "no SP alignment fault" in `hreach`/`hready`; the
access descriptor's tag-check flag is the model's `Rn ≠ 31` (`storeCallB`, `storeVAB`).
`storeU_runB`, `storeU_case_runB`, `storeU_instrB`, `storeU_stepB`, `storeU_gprB` (the planned
write at `baseVal Rn + off`, PC + 4, GPRs unchanged), `storeU_memB`. the example’s
`str x?, [sp, #imm]`.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false
variable {F : Type}

/-- `KitStore.storeCall` for ANY base: address `baseVal Rn r + off` (`SP_EL0` for `Rn = 31`),
tag-check flag `Rn ≠ 31` as the model's `storeUProg`. -/
def storeCallB (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64) (Dc : AccessDescriptor)
    (r : Regs) : Call Unit :=
  Call.mem (Mem.Call.write (KitLdpPost.baseVal Rn r + off)
    (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
    (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc r)
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt r)))

/-- The store's address at registers `r`, any base. -/
abbrev storeVAB (Rn : BitVec 5) (off : BitVec 64) (r : Regs) : BitVec 64 :=
  KitLdpPost.baseVal Rn r + off

/-- **`storeUProg` run** (any base; no SP alignment fault for `Rn = 31`): the one write, then the
    SPE tail. -/
theorem storeU_runB (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (storeCallB dsz Rn Rt off Dc s.regs).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off).run s = .ok () t ∧
      t.mem = t1.mem ∧ t.regs = storeRegs t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4463 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4464 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨t1, hc, hP⟩ := hcall s5 D (r5.trans e4) (m5.trans f4)
  refine ⟨s5, t1, { t1 with regs := storeRegs t1.regs }, r5.trans e4, m5.trans f4, hP, ?_, rfl,
    rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.storeUProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  rw [h5, run_peek]
  rw [run_call _ _ _ () t1 (by rw [e4, r5.trans e4]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [storeRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [storeRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **`storeU` case run.** A case program runs as `storeU_runB` from the post-prefix state. -/
theorem storeU_case_runB (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int)
    (ks : List Nat) (x : F) (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (p : Prog) (hp : BtiCaseProg E see ks x p) (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s.regs) =
        false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s.regs → st.mem = s.mem →
      ∃ t, (storeCallB dsz Rn Rt off Dc (Register.SEE.set see s.regs)).run st = .ok () t ∧
        P st t) :
    ∃ st t1 t, st.regs = Register.SEE.set see s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      p.run s = .ok () t ∧ t.mem = t1.mem ∧ t.regs = storeRegs t1.regs := by
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  obtain ⟨sb, hb, rb, mb⟩ := bumps_run ks s'
  have rb' : sb.regs = Register.SEE.set see s.regs := rb
  have hrun : p.run s = (E.prog x).run sb := by
    rcases hp with rfl | rfl
    · unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
      rw [run_setRegs]
      exact hb _
    · unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
      rw [run_setRegs]
      refine (hb _).trans ?_
      have hf : btiFault sb = false := by
        unfold btiFault at hbti ⊢
        rw [rb]
        exact hbti
      rw [run_test, hf]
      rfl
  obtain ⟨st, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    storeU_runB dsz Rn Rt off sb (fun h => by rw [rb']; exact hsp h) hpure P (fun st Dc e m => by
      rw [rb']
      exact hcall st Dc (e.trans rb') (m.trans mb))
  refine ⟨st, t1, t, est.trans rb', mst.trans mb, hP, ?_, hm, hr⟩
  rw [hrun, hE]
  exact ht

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

theorem storeU_instrB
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
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ t, (storeCallB dsz Rn Rt off Dc (Register.SEE.set see s0.regs)).run st = .ok () t ∧
          P st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧ P st t1 ∧
      sMid.mem = t1.mem ∧ sMid.regs = storeRegs t1.regs ∧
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
      CertiFFI.Card.Execution.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon f D hdata w' hcf x hx
        (BtiCaseProg E see ks x) (hc ▸ btiCaseProg_cases E see ks real x) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        storeU_case_runB E see ks x dsz Rn Rt off hE _ (hshape d hd cs hcs) sExec hb0 hsp0
          hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, hok, _, _⟩ :=
        storeU_case_runB E see ks x dsz Rn Rt off hE _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0
          hpure P hc0
      rw [hok] at herr
      cases herr

theorem storeU_stepB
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ t, (storeCallB dsz Rn Rt off Dc (Register.SEE.set see s0.regs)).run st = .ok () t ∧
          P st t)
    (hframe : ∀ st t, P st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set see sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] (storeRegs t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, hreach', hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    storeU_instrB I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx dsz Rn
      Rt off hE hpure P hreach endFp hend
  obtain ⟨hWpc, hWbt, hWps⟩ := storeRegs_frame t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWps, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, st, t1, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc, hFbt, hFpc, est] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get (Register.SEE.set see sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach'
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

section Mem
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

theorem storeU_gprB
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (storeVAB Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State),
      PlannedWritePost st (KitLdpPost.baseVal Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)) t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr := by
  obtain ⟨sExec, st, t1, hp, est, mst, hPv, hmt, hpc, ha⟩ :=
    storeU_stepB I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf E see ks hc x hx dsz
      Rn Rt off hE hpure
      (fun st t => PlannedWritePost st (storeVAB Rn off st.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs)) t)
      (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, fun st Dc est mst => by
        obtain ⟨hW, hal⟩ := (hready s0 hr).2.2 st Dc est mst
        obtain ⟨t', hrun, hpost⟩ := writeCall_post hW rfl rfl hal _
        refine ⟨t', ?_, hpost⟩
        rw [← est]
        exact hrun⟩)
      (fun st t hpost => by rw [hpost.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hsg : st.regs.gpr = s.regs.gpr := by rw [est, see_gpr, hg]
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hrn : storeVAB Rn off st.regs = KitLdpPost.baseVal Rn s.regs + off := by
    unfold storeVAB
    rw [est, KitLdpPost.baseVal_see, KitLdpPost.baseVal_congr _ hg hspE]
  refine ⟨st, t1, ?_, hmt, hpc, ?_⟩
  · rw [← hrn, ← storeData_congr dsz Rt hsg]
    exact hPv
  · rw [gpr_of_endAgree ha, storeRegs_gpr, hPv.1, hsg]

theorem storeU_memB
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
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (storeVAB Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧
      PlannedWritePost st (storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs)) t1 ∧
      sMid.mem = t1.mem ∧ sMid.regs = storeRegs t1.regs ∧
      EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine storeU_instrB I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx
    dsz Rn Rt off hE hpure _ (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1,
      fun st Dc est mst => ?_⟩)
    endFp hend
  obtain ⟨hW, hal⟩ := (hready s0 hr).2.2 st Dc est mst
  obtain ⟨t', hrun, hpost⟩ := writeCall_post hW rfl rfl hal _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

end Mem

end CertiFFI.Card.Rules.Release.Export.KitStore
end
