/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadPost

/-!
# `Release.Export.KitStorePost`: single stores with base writeback, one instruction

Every form whose cases are the decode prefix, the optional branch-target
check and `LdstKit.storeProg l1 l2 dsz Rn Rt off post true false false tc`
(STR, STRB, STRH, post-index and pre-index, with no writeback overlap).
After the prefix the program draws the access descriptor, reads the base
(`SP_EL0` for `Rn = 31`, after the SP alignment check, whose fault is
excluded by hypothesis), takes the store data from the entry value of
`Rt` (`Rt = 31` stores zero), does ONE write of `dbytes dsz` bytes at the
base (post-index) or at base plus offset (pre-index), then writes the base
back as base plus offset and runs the SPE tail. The write call's outcome
is a hypothesis. Only successful execution is described.
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.KitLoad (bumps_run)
open IsaWitness.Release.Export.SvebM1b (run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStorePost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.KitLoad (bumps_run)
open CertiFFI.Card.Rules.Release.Export.KitLoadPost (accessAt)
set_option autoImplicit false

/-- The registers after the base writeback to `a` and the SPE tail, from
the post-write registers `r`. -/
def baseRegs (Rn : BitVec 5) (a : BitVec 64) (r : Regs) : Regs :=
  let r3 := if Rn.toNat = 31 then { r with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

/-- The store program with writeback, a known base and the register's own data. -/
def storeWbProg (l1 l2 dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64) (post tc : Bool) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.storeProg l1 l2 dsz Rn Rt off post true false false tc

/-- The store's one write call at registers `r`. -/
def writeCall (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64) (post tc : Bool)
    (D : AccessDescriptor) (r : Regs) : Call Unit :=
  Call.mem (Mem.Call.write (accessAt post (baseVal Rn r) off)
    (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
    (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D r)
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt r)))

theorem storeWb_run (l1 l2 dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (post tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (writeCall dsz Rn Rt off post tc D s.regs).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (storeWbProg l1 l2 dsz Rn Rt off post tc).run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = baseRegs Rn (baseVal Rn s.regs + off) t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump l1 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump l2 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  have e5 : s5.regs = s.regs := r5.trans e4
  have f5 : s5.mem = s.mem := m5.trans f4
  obtain ⟨t1, hc, hP⟩ := hcall s5 D e5 f5
  refine ⟨s5, t1, { t1 with regs := baseRegs Rn (baseVal Rn s.regs + off) t1.regs }, e5, f5,
    hP, ?_, rfl, rfl⟩
  unfold storeWbProg IsaWitness.Forms.Impl.LdstKit.storeProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek, h5]
  have hbv : baseVal Rn s4.regs = baseVal Rn s.regs := by rw [e4]
  unfold IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [Bool.false_eq_true, ite_false, hbv]
  rw [run_peek]
  rw [run_call _ _ _ () t1 (by rw [e4, e5]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail
  simp only [Bool.false_eq_true, ite_false, ite_true]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [baseRegs, hR, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [baseRegs, hR, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setX
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [baseRegs, hR, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [baseRegs, hR, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- A case program runs as `storeWb_run` from the post-prefix state, given
the branch-target check off there. -/
theorem storeWb_case_run (see : Int) (ks : List Nat) (l1 l2 dsz : Nat)
    (Rn Rt : BitVec 5) (off : BitVec 64) (post tc : Bool) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
      (IsaWitness.Forms.Impl.EodCases.eodW b (storeWbProg l1 l2 dsz Rn Rt off post tc)))
    (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hsp : Rn.toNat = 31 →
      IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s.regs) = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set see s.regs → st.mem = s.mem →
      ∃ t, (writeCall dsz Rn Rt off post tc D (Register.SEE.set see s.regs)).run st = .ok () t ∧
        P st t) :
    ∃ st t1 t, st.regs = Register.SEE.set see s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = baseRegs Rn (baseVal Rn (Register.SEE.set see s.regs) + off) t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  obtain ⟨sb, hb, rb, mb⟩ := _root_.IsaWitness.Release.Export.KitLoad.bumps_run ks s'
  have rb' : sb.regs = Register.SEE.set see s.regs := rb
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
      (IsaWitness.Forms.Impl.EodCases.eodW b
        (storeWbProg l1 l2 dsz Rn Rt off post tc))).run s =
      (storeWbProg l1 l2 dsz Rn Rt off post tc).run sb := by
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
  obtain ⟨st, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    storeWb_run l1 l2 dsz Rn Rt off post tc sb (fun h => by rw [rb']; exact hsp h)
      hpure P (fun st D e m => by
        rw [rb']
        exact hcall st D (e.trans rb') (m.trans mb))
  refine ⟨st, t1, t, est.trans rb', mst.trans mb, hP, hrun.trans ht, hm, ?_⟩
  rw [hr, rb']

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- An `.instr` cycle of any form whose cases at `x` are the decode
prefix, the optional branch-target check and `storeWbProg`: ONE write at
the base (post-index) or at base plus offset (pre-index), then the base
writeback and the SPE tail (`baseRegs`). -/
theorem storeWb_instr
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
    (see : Int) (ks : List Nat) (l1 l2 dsz : Nat) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog real x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (storeWbProg l1 l2 dsz Rn Rt off post tc)))
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 →
        IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ t, (writeCall dsz Rn Rt off post tc Dc (Register.SEE.set see s0.regs)).run st =
          .ok () t ∧ P st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧ P st t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = baseRegs Rn (baseVal Rn (Register.SEE.set see sExec.regs) + off) t1.regs ∧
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
            (storeWbProg l1 l2 dsz Rn Rt off post tc)))
        hshape d' hd' c' hc'
    obtain ⟨hb0, hsp0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        storeWb_case_run see ks l1 l2 dsz Rn Rt off post tc _ (hsh d hd cs hcs) sExec
          hb0 hsp0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, hok, _, _⟩ :=
        storeWb_case_run see ks l1 l2 dsz Rn Rt off post tc _ (hsh d0 hd0 c0' hc0') sX
          hb0 hsp0 hpure P hc0
      rw [hok] at herr
      cases herr

/-- Every case of `strb` post-index with no writeback overlap. -/
theorem strbPost_shape (x : Forms.LoadStore.StrbImmPost.Fields)
    (hov : Forms.LoadStore.StrbImmPost.overlap x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.StrbImmPost.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StrbImmPost.form.seeIndex [4528, 4529, 4530]
        (IsaWitness.Forms.Impl.EodCases.eodW b (storeWbProg 4463 4464 8 x.Rn x.Rt
          (Forms.LoadStore.StrbImmPost.offset x) true true)) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StrbImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, Forms.LoadStore.StrbImmPost.dsz,
      storeWbProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StrbImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, Forms.LoadStore.StrbImmPost.dsz,
      storeWbProg]⟩
  · cases hc2

end CertiFFI.Card.Rules.Release.Export.KitStorePost
end
