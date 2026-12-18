/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRegForm

/-!
# `Release.Export.SvebLdp`: the 64-bit signed-offset load pair, run (Doug D1746; M1b B1b-1a)

`ldp Xt, Xt2, [Xn, #imm]` with `Xn ≠ SP`, `Xt ≠ Xt2` and `FEAT_LSE2`: after the decode prefix and
the branch-target check, the program draws the access descriptor, reads the base, does ONE paired
16-byte read (`Mem.Call.readP`), writes `Xt` and `Xt2` from its halves (endianness from the
registers after the read) and runs the SPE tail. The read call's outcome is a hypothesis
(`hcall`), stated at every state with the pre-call registers and memory.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
set_option autoImplicit false

/-- Step lemmas for `Prog.run`. -/
theorem run_bump (k : Nat) (s : State) : ∃ s', (∀ p : Prog, (Prog.bump k p).run s = p.run s') ∧
    s'.regs = s.regs ∧ s'.mem = s.mem :=
  ⟨{ s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }, fun _ => rfl, rfl,
    rfl⟩

theorem skipSites_run (ks : List Nat) (s : State) : ∃ s', skipSites ks s = .ok () s' ∧
    s'.regs = s.regs ∧ s'.mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨s', h, e, m⟩ :=
      ih { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }
    exact ⟨s', h, e, m⟩

theorem run_skip (ks : Regs → List Nat) (s : State) : ∃ s',
    (∀ p : Prog, (Prog.skip ks p).run s = p.run s') ∧ s'.regs = s.regs ∧ s'.mem = s.mem := by
  obtain ⟨s', h, e, m⟩ := skipSites_run (ks s.regs) s
  refine ⟨s', fun p => ?_, e, m⟩
  show (do let s ← get; skipSites (ks s.regs); p.run) s = p.run s'
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

theorem run_choose {α : Type} (site : Nat) (u : Undef α) (hu : u.Pure)
    (s : State) : ∃ v s', (∀ k : α → Prog, (Prog.choose site u k).run s = (k v).run s') ∧
      s'.regs = s.regs ∧ s'.mem = s.mem := by
  let s1 : State := { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
  have hl : (PreSail.occLabel site : SailM ChoiceLabel) s = .ok (.occ site (s.choiceOcc.getD site
      0)) s1 :=
    rfl
  obtain ⟨v, hv⟩ := hu (.occ site (s.choiceOcc.getD site 0)) s1
  refine ⟨v, s1, fun k => ?_, rfl, rfl⟩
  show (do let l ← PreSail.occLabel site; let v ← u.run l; (k v).run) s = (k v).run s1
  simp only [bind, EStateM.bind, hl, hv]

theorem run_call {α : Type} (c : State → Call α) (k : α → Prog) (s : State) (v : α) (t : State)
    (h : (c s).run s = .ok v t) : (Prog.call c k).run s = (k v).run t := by
  show (do let s ← get; let v ← (c s).run; (k v).run) s = (k v).run t
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

private theorem run_call_error {α : Type} (c : State → Call α) (k : α → Prog) (s : State)
    (e : Sail.Error ArmFull.exception) (t : State)
    (h : (c s).run s = .error e t) : (Prog.call c k).run s = .error e t := by
  show (do let s ← get; let v ← (c s).run; (k v).run) s = .error e t
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

theorem run_peek {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

theorem run_setRegs (g : State → Regs → Regs) (fp : Footprint) (k : Prog) (s : State) :
    (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl

theorem run_test (c : State → Bool) (p q : Prog) (s : State) :
    (Prog.test c p q).run s = if c s then p.run s else q.run s := by
  show (do let s ← get; if c s then p.run else q.run) s = _
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  split <;> rfl

/-- The registers after the pair writes and the SPE tail, from the post-read registers `r`. -/
def pairRegs (Rt Rt2 : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r :
    Regs) : Regs :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves 64 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
      (BitVec.castWidth v)
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2
      (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt (IsaWitness.Forms.Impl.LdstKit.pval false
        h.1) r)
  if Register.SPESampleInFlight.get r2 then IsaWitness.Forms.Impl.LdstKit.speGPR r2 else r2

/-- **The pair-load program by the read call's outcome.** At the post-draw state `st` (registers
and memory of `s`) and drawn descriptor `D`: if the paired read returns `v` the program runs ok,
writing `Xt`, `Xt2` from `v` (`pairRegs`); if the read fails with `e`, the program fails with `e`
at the same state. -/
theorem pairLoad_cases (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (hRn : Rn.toNat ≠ 31)
    (s : State) (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure) :
    ∃ (st : State) (D : AccessDescriptor), st.regs = s.regs ∧ st.mem = s.mem ∧
      (∀ (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (t1 : State),
        (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs + off)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs)
          true)).run st = .ok v t1 →
        ∃ t, (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off false false false
            false true).run s = .ok () t ∧ t.mem = t1.mem ∧
          t.regs = pairRegs Rt Rt2 v t1.regs) ∧
      (∀ (e : Sail.Error ArmFull.exception) (t1 : State),
        (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs + off)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs)
          true)).run st = .error e t1 →
        (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off false false false false
          true).run s = .error e t1) := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  refine ⟨s5, D, e5, f5, fun v t1 hc => ?_, fun e t1 hc => ?_⟩
  · obtain ⟨s6, h6, r6, m6⟩ := run_bump 739 t1
    obtain ⟨s7, h7, r7, m7⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s6
    obtain ⟨s8, h8, r8, m8⟩ := run_bump 667 s7
    have e8 : s8.regs = t1.regs := by rw [r8, r7, r6]
    have f8 : s8.mem = t1.mem := by rw [m8, m7, m6]
    refine ⟨{ s8 with regs := pairRegs Rt Rt2 v t1.regs }, ?_, f8, rfl⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
      rw [h1, h2, h3]
      unfold IsaWitness.Forms.Impl.Mem.accGPRProg
      rw [h4, h5]
      rw [run_peek]
      unfold IsaWitness.Forms.Impl.LdstKit.baseProg
      rw [ite_eq_right_of_eq_false _ _ (eq_false hRn), run_peek, run_test]
      have hl : (featureAt s5.regs .FEAT_LSE2 && !false) = true := by rw [e5, hlse]; rfl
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
  · unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
    rw [h1, h2, h3]
    unfold IsaWitness.Forms.Impl.Mem.accGPRProg
    rw [h4, h5, run_peek]
    unfold IsaWitness.Forms.Impl.LdstKit.baseProg
    rw [ite_eq_right_of_eq_false _ _ (eq_false hRn), run_peek, run_test]
    have hl : (featureAt s5.regs .FEAT_LSE2 && !false) = true := by rw [e5, hlse]; rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
    exact run_call_error _ _ _ e t1 (by rw [e5]; exact hc)

theorem pairLoad_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (hRn : Rn.toNat ≠ 31)
    (s : State) (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs +
          off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs) true)).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false Rn Rt Rt2 off false false false false
          true).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = pairRegs Rt Rt2 v t1.regs := by
  obtain ⟨st, D, e, f, hok, -⟩ := pairLoad_cases Rn Rt Rt2 off hRn s hlse hpure
  obtain ⟨v, t1, hc, hP⟩ := hcall st D e f
  obtain ⟨t, ht, hm, hr⟩ := hok v t1 hc
  exact ⟨st, v, t1, t, e, f, hP, ht, hm, hr⟩

/-- The `LdpOffset` program at the fields `x`: `pairLoadProg` for 64-bit, no write-back. -/
def ldpProg (x : Forms.LoadStore.LdpOffset.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false x.Rn x.Rt x.Rt2
      (Forms.LoadStore.LdpOffset.offset x) false false
    false false (Forms.LoadStore.LdpOffset.tc x)

/-- Every case of `ldp` (64-bit, `Xt ≠ Xt2`) is the decode prefix, the optional branch-target
check, then `ldpProg`. -/
theorem ldp_shape (x : Forms.LoadStore.LdpOffset.Fields) (hsf : x.sf = 1#1)
    (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (real : Type) [SailReal real] :
    ∀ c ∈ Forms.LoadStore.LdpOffset.data.cases, ∃ b : Bool,
      c.prog real x = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)) := by
  intro c hc
  have hd : Forms.LoadStore.LdpOffset.dsz x = 64 := by simp [Forms.LoadStore.LdpOffset.dsz, hsf]
  rcases List.mem_cons.1 hc with rfl | hc1
  · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdpOffset.D,
      IsaWitness.Forms.Impl.LdstKit.pairOverlapLD, Forms.LoadStore.LdpOffset.ovWB,
          IsaWitness.Forms.Impl.LdstKit.ldpOverlap, hne, hd,
      ldpProg]⟩
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, Forms.LoadStore.LdpOffset.D,
      IsaWitness.Forms.Impl.LdstKit.pairOverlapLD, Forms.LoadStore.LdpOffset.ovWB,
          IsaWitness.Forms.Impl.LdstKit.ldpOverlap, hne, hd,
      ldpProg]⟩
  · cases hc2

/-- **`ldp` case run.** From `s`, a case program of `ldp` at `x` runs as `pairLoad_run` from the
post-prefix state (registers `SEE.set see s.regs`), given the branch-target check off there. -/
theorem ldp_case_run (real : Type) [SailReal real] (x : Forms.LoadStore.LdpOffset.Fields)
    (hRn : x.Rn.toNat ≠ 31) (p : Prog) (hp : ∃ b : Bool, p =
        IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg
            x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s.regs) } = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s.regs +
        Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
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
  have htc : Forms.LoadStore.LdpOffset.tc x = true := by
    simp [Forms.LoadStore.LdpOffset.tc, hRn]
  have hl' : featureAt s'.regs .FEAT_LSE2 = true := hlse
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ := pairLoad_run x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpOffset.offset x) hRn s' hl' hpure P
    (fun st D e m => by
      have := hcall st D e m
      exact this)
  refine ⟨st, v, t1, t, est, mst, hP, ?_, hm, hr⟩
  rw [hrun]
  unfold ldpProg
  rw [htc]
  exact ht

end CertiFFI.Card.Rules.Release.Export.SvebM1b
