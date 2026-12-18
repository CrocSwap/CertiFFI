/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost

/-!
# `Release.Export.KitStp`: the 64-bit store pair, offset and pre-index (Doug D1999; kit L3)

`stp Xt, Xt2, [Xn|SP, #imm]` (`StpOffset`) and `stp Xt, Xt2, [Xn|SP, #imm]!` (`StpPre`), `sf = 1`,
no writeback overlap (`ovST = false`: reviewer-3 S5 refuses `Rt`/`Rt2 = Rn` with writeback),
`FEAT_LSE2`: after the decode prefix and the branch-target check, the program draws the access
descriptor, reads the base (`SP_EL0` for `Rn = 31`, after the SP alignment check, excluded by
hypothesis), reads `X[Rt]` and `X[Rt2]` (`storeData`), does ONE paired 16-byte write at
`base + imm` of `pairFull` of the two (little-endian: `Xt` low), then the writeback of
`base + imm` (pre-index only) and the SPE tail (`stpRegs`). As `KitLdpPost.ldpPost_instr`: the
write call's outcome is a hypothesis; `KitStoreUMem`'s planned-write post discharges it.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
set_option autoImplicit false

/-- The registers after the writeback (to `a`, when `wb`) and the SPE tail, from the post-write
registers `r`. -/
def stpRegs (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs) : Regs :=
  let r3 := if wb then (if Rn.toNat = 31 then { r with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r) else r
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

/-- The pair data: `pairFull` of `X[Rt]`, `X[Rt2]` at the endianness `bigEnd r`. -/
def stpData (Rt Rt2 : BitVec 5) (r : Regs) :
    BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull 64
    (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r)
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt2 r))

/-- **The store-pair program run** (64-bit, signed offset, `post = false`, no overlap). -/
theorem pairStore_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (wb tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D s.regs) true
        (stpData Rt Rt2 s.regs))).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 Rn Rt Rt2 off false wb false false
          tc).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = stpRegs Rn wb (baseVal Rn s.regs + off) t1.regs := by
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
  refine ⟨s10, t1, { t1 with regs := stpRegs Rn wb (baseVal Rn s.regs + off) t1.regs },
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
  simp only [Bool.not_false, ite_true, hbv]
  rw [run_call _ _ _ () t1 (by
    rw [e10, e6, e5]
    exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail IsaWitness.Forms.Impl.LdstKit.setBase
    IsaWitness.Forms.Impl.LdstKit.speTail IsaWitness.Forms.Impl.LdstKit.setX
  cases wb
  · simp only [Bool.false_eq_true, ite_false]
    rw [run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [stpRegs, Bool.false_eq_true, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [stpRegs, Bool.false_eq_true, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · simp only [ite_true, Bool.false_eq_true, ite_false]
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

/-- The `StpOffset` program at the fields `x` (64-bit, no overlap): `pairStoreProg` at
`base + imm`. -/
def stpOffProg (x : Forms.LoadStore.StpOffset.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpOffset.offset x) false false false false (Forms.LoadStore.StpOffset.tc x)

/-- Every case of `stp (signed offset)` (64-bit, no writeback overlap) is the decode prefix, the
optional branch-target check, then `stpOffProg`. -/
theorem stpOff_shape (x : Forms.LoadStore.StpOffset.Fields) (hsf : x.sf = 1#1)
    (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.StpOffset.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (stpOffProg x)) := by
  intro c hc
  have hd : Forms.LoadStore.StpOffset.dsz x = 64 := by simp [Forms.LoadStore.StpOffset.dsz, hsf]
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StpOffset.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, hd, stpOffProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StpOffset.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, hd, stpOffProg]⟩
  · cases hc2

/-- **`stp (signed offset)` case run.** A case program runs as `pairStore_run` from the post-prefix
state, given the branch-target check off there. -/
theorem stpOff_case_run (x : Forms.LoadStore.StpOffset.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (stpOffProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
      (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs) +
            Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
          (Forms.LoadStore.StpOffset.tc x) D
          (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs)) true
        (stpData x.Rt x.Rt2
          (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs)))).run st =
        .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs ∧
      st.mem = s.mem ∧ P st t1 ∧ p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = stpRegs x.Rn false (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.StpOffset.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (stpOffProg x))).run s = (stpOffProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  obtain ⟨st, t1, t, est, mst, hP, ht, hm, hr⟩ := pairStore_run x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpOffset.offset x) false (Forms.LoadStore.StpOffset.tc x) s' hsp hlse hpure P
    hcall
  exact ⟨st, t1, t, est, mst, hP, hrun.trans ht, hm, hr⟩


/-- The `StpPre` program at the fields `x` (64-bit, no overlap): `pairStoreProg` at
`base + imm`, with writeback. -/
def stpPreProg (x : Forms.LoadStore.StpPre.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpPre.offset x) false true false false (Forms.LoadStore.StpPre.tc x)

/-- Every case of `stp (pre-index)` (64-bit, no writeback overlap) is the decode prefix, the
optional branch-target check, then `stpPreProg`. -/
theorem stpPre_shape (x : Forms.LoadStore.StpPre.Fields) (hsf : x.sf = 1#1)
    (hov : Forms.LoadStore.StpPre.ovST x = false)
    (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.StpPre.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPre.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (stpPreProg x)) := by
  intro c hc
  have hd : Forms.LoadStore.StpPre.dsz x = 64 := by simp [Forms.LoadStore.StpPre.dsz, hsf]
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StpPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, hd, stpPreProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.StpPre.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, hov, hd, stpPreProg]⟩
  · cases hc2

/-- **`stp (pre-index)` case run.** A case program runs as `pairStore_run` from the post-prefix
state, given the branch-target check off there. -/
theorem stpPre_case_run (x : Forms.LoadStore.StpPre.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPre.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (stpPreProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
      (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs) +
            Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
          (Forms.LoadStore.StpPre.tc x) D
          (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs)) true
        (stpData x.Rt x.Rt2
          (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs)))).run st =
        .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs ∧
      st.mem = s.mem ∧ P st t1 ∧ p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.StpPre.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (stpPreProg x))).run s = (stpPreProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  obtain ⟨st, t1, t, est, mst, hP, ht, hm, hr⟩ := pairStore_run x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpPre.offset x) true (Forms.LoadStore.StpPre.tc x) s' hsp hlse hpure P
    hcall
  exact ⟨st, t1, t, est, mst, hP, hrun.trans ht, hm, hr⟩


variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3 `stpOff_instr`**: an `.instr` cycle of `stp (signed offset)` (64-bit, no writeback
overlap): ONE paired 16-byte write of `stpData` at `base + imm` (`SP_EL0` for `Rn = 31`, with
the SP alignment check passing, `hsp`), then the SPE tail (`stpRegs`). -/
theorem stpOff_instr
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
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) +
              Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D
            (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)) true
          (stpData x.Rt x.Rt2
            (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)))).run st =
          .ok () t ∧ P st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn false (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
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
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.StpOffset.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.StpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (stpOffProg x)))
        (stpOff_shape x hsf hov real) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        stpOff_case_run x _ (hshape d hd cs hcs) sExec hb0 hsp0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, hok, _, _⟩ :=
        stpOff_case_run x _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr

/-- **L3 `stpPre_instr`**: an `.instr` cycle of `stp (pre-index)` (64-bit, no writeback overlap):
ONE paired 16-byte write of `stpData` at `base + imm` (`SP_EL0` for `Rn = 31`, with the SP
alignment check passing, `hsp`), then the base writeback to `base + imm` and the SPE tail
(`stpRegs`). -/
theorem stpPre_instr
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
        s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) +
              Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)) true
          (stpData x.Rt x.Rt2
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)))).run st =
          .ok () t ∧ P st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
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
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.StpPre.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.StpPre.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (stpPreProg x)))
        (stpPre_shape x hsf hov real) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        stpPre_case_run x _ (hshape d hd cs hcs) sExec hb0 hsp0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, hok, _, _⟩ :=
        stpPre_case_run x _ (hshape d0 hd0 c0' hc0') sX hb0 hsp0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.KitStp
