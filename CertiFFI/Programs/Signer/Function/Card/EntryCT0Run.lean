/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Sec
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Walk
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Progress
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Close
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryBridge
import CertiFFI.Card.Bridge.ModelIface.Step.Export.HalfA6

/-!
# CT0 entry card, part (a): the uninterrupted runs

The bridge from `CT0X` to the card-level CT0 (`ct0C_closed`): both entries meet `CardEntryC` and
the pair is `SLow` under the card's entry label, with one walk baseline (the first entry's
registers). The baseline is shared because the entries differ only in user content, and the three
user-content `PSTATE` bits that the baseline pins (`DIT`, `TCO`, `SSBS`) are equal.
-/

open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public section

namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open CertiFFI.Card.Interrupt.Entry
open IsaWitness.Std (State)
open IsaWitness.Std.Leak (userContentOf UserContentRegsEq)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBase walkOff64 pinPS)

set_option autoImplicit false
set_option maxRecDepth 20000

/-- The first entry's registers are a walk baseline for the second. -/
theorem walkBase_pair {s₁ s₂ : State} (h : UserContentRegsEq s₁.regs s₂.regs)
    (dit : s₂.regs.PSTATE.DIT = s₁.regs.PSTATE.DIT)
    (tco : s₂.regs.PSTATE.TCO = s₁.regs.PSTATE.TCO)
    (ssbs : s₂.regs.PSTATE.SSBS = s₁.regs.PSTATE.SSBS) :
    WalkBase s₁.regs s₂ := by
  unfold WalkBase
  unfold UserContentRegsEq at h
  generalize s₂.regs = R at h dit tco ssbs ⊢
  generalize s₁.regs = r at h dit tco ssbs ⊢
  rw [h]
  rw [h] at dit tco ssbs
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro reg hr
    have n1 : reg ≠ .TPIDR_EL0 := by rintro rfl; exact absurd hr (by decide)
    have n2 : reg ≠ .TPIDR2_EL0 := by rintro rfl; exact absurd hr (by decide)
    have n3 : reg ≠ .SPSR_EL1 := by rintro rfl; exact absurd hr (by decide)
    have n4 : reg ≠ .SPSR_EL2 := by rintro rfl; exact absurd hr (by decide)
    simp [userContentOf, ArmFull.Register.TPIDR_EL0, ArmFull.Register.TPIDR2_EL0,
      ArmFull.Register.SPSR_EL1, ArmFull.Register.SPSR_EL2, n1, n2, n3, n4]
  · simp [userContentOf, ArmFull.Register.TPIDR_EL0, ArmFull.Register.TPIDR2_EL0,
      ArmFull.Register.SPSR_EL1, ArmFull.Register.SPSR_EL2] at dit tco ssbs ⊢
    simp [pinPS, dit, tco, ssbs]


section Paths
open OSWitness.Machine (RunStep VA)
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.Cycle (UserCycle)

theorem runG_end_el {inv : IsaWitness.Std.Cycle.InventoryWitnesses} {n : Nat} {u z : State}
    (run : RunG (UserCycle Rat inv) n u z) (el : u.regs.PSTATE.EL = 0#2) :
    z.regs.PSTATE.EL = 0#2 := by
  induction run with
  | zero => exact el
  | succ step _ ih => exact ih step.2.2.2

/-- A user-cycle run is a path on user edges, each pre-state on the run. -/
theorem pathOfRun {inv : IsaWitness.Std.Cycle.InventoryWitnesses} (main : Nat) (k : LinuxK)
    {n : Nat} {u z : State} (run : RunG (UserCycle Rat inv) n u z)
    (el : u.regs.PSTATE.EL = 0#2) :
    ∃ xs ks os, PathOf (user main) k u xs ks os k z ∧ xs.length = n ∧
      ∀ (i : Nat) (h : i < xs.length), RunG (UserCycle Rat inv) i u xs[i].pre ∧
        RunG (UserCycle Rat inv) (i + 1) u xs[i].post := by
  induction run with
  | zero => exact ⟨[], [k], [], .nil _ _, rfl, by simp⟩
  | @succ n u t z step rest ih =>
    obtain ⟨xs, ks, os, p, len, each⟩ := ih step.2.2.2
    let st : RunStep := ⟨main, false, .cycle, u, t⟩
    have one : user main k st .user k := ⟨rfl,rfl,rfl,rfl,rfl,step.1,el,step.2.2.2⟩
    refine ⟨st :: xs, k :: ks, .user :: os, .cons rfl one p, by simp [len], ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨.zero _, .succ step (.zero _)⟩
    | succ i =>
      obtain ⟨r, r'⟩ := each i (by simpa using hi)
      exact ⟨.succ step r, .succ step r'⟩

/-- User edges are deterministic. -/
theorem user_det {main : Nat} {k k₁ k₂ : LinuxK} {st₁ st₂ : RunStep}
    {o₁ o₂ : OSWitness.Standard.V1ProcessFrame.Source}
    (h₁ : user main k st₁ o₁ k₁) (h₂ : user main k st₂ o₂ k₂) (pre : st₁.pre = st₂.pre) :
    st₁ = st₂ ∧ k₁ = k₂ := by
  obtain ⟨_, n₁, c₁, e₁, kk₁, cy₁, _, _⟩ := h₁
  obtain ⟨_, n₂, c₂, e₂, kk₂, cy₂, _, _⟩ := h₂
  unfold OSWitness.Machine.SailCycleV42 at cy₁ cy₂
  rw [pre, cy₂] at cy₁
  injection cy₁ with _ post
  rcases st₁ with ⟨a1, b1, c1, d1, f1⟩
  rcases st₂ with ⟨a2, b2, c2, d2, f2⟩
  simp only at n₁ n₂ c₁ c₂ e₁ e₂ pre post
  subst n₁ n₂ c₁ c₂ e₁ e₂ pre post
  exact ⟨rfl, kk₁.symm.trans kk₂⟩

/-- The first-return path on user edges is unique. -/
theorem first_unique {main : Nat} {ret : VA} {k : LinuxK} {s : State} {xs₁ : List RunStep}
    {ks₁ : List LinuxK} {os₁ : List OSWitness.Standard.V1ProcessFrame.Source} {k₁ : LinuxK}
    {t₁ : State} (p₁ : PathOf (user main) k s xs₁ ks₁ os₁ k₁ t₁) :
    CardReturned ret t₁ → (∀ st ∈ xs₁, ¬ CardReturned ret st.pre) →
    ∀ {xs₂ ks₂ os₂ k₂ t₂}, PathOf (user main) k s xs₂ ks₂ os₂ k₂ t₂ → CardReturned ret t₂ →
      (∀ st ∈ xs₂, ¬ CardReturned ret st.pre) → xs₁ = xs₂ ∧ t₁ = t₂ := by
  induction p₁ with
  | nil k s =>
    intro r₁ _ xs₂ ks₂ os₂ k₂ t₂ p₂ _ f₂
    cases p₂ with
    | nil => exact ⟨rfl, rfl⟩
    | cons hpre _ _ => exact absurd (hpre ▸ r₁) (f₂ _ List.mem_cons_self)
  | cons hpre e rest ih =>
    intro r₁ f₁ xs₂ ks₂ os₂ k₂ t₂ p₂ r₂ f₂
    cases p₂ with
    | nil => exact absurd (hpre ▸ r₂) (f₁ _ List.mem_cons_self)
    | cons hpre' e' rest' =>
      obtain ⟨hst, hk⟩ := user_det e e' (hpre.trans hpre'.symm)
      subst hst hk
      obtain ⟨a, b⟩ := ih r₁ (fun x hx => f₁ x (List.mem_cons_of_mem _ hx)) rest' r₂
        (fun x hx => f₂ x (List.mem_cons_of_mem _ hx))
      exact ⟨by rw [a], b⟩

end Paths


section Bridge
open OSWitness.Machine (RunStep VA)
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.Cycle (UserCycle)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.SveV1Closed
attribute [local instance] missingSysValid s3V2Top_Facts
attribute [local instance] modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet
attribute [local instance] step_S3ExecChain step_S3MemHelpers
attribute [local instance] arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd
attribute [local instance] step_StepFacts

/-- `limbSec` is the card's operand read-PA set. -/
theorem limbSec_eq_operand (pa pb : BitVec 64) (s : State) :
    limbSec pa pb s = EntryTransfer.operandPAs s pa pb := by
  funext q
  apply propext
  constructor
  · rintro ⟨v, hv, i, hi, c, hc, q', u, ho, rfl⟩
    exact EntryTransfer.operand_read hv i hi c hc q' u ho
  · rintro ⟨v, hv, i, hi, h⟩
    unfold IsaWitness.Std.Translate.el0ReadPA? at h
    cases hc : IsaWitness.Std.Translate.cfgAt s (v + 8#64 + BitVec.ofNat 64 i) with
    | none => simp [hc] at h
    | some c =>
      cases ho : IsaWitness.Std.Translate.okResult (IsaWitness.Std.Translate.translate c
          (IsaWitness.Std.Translate.memOf s) ⟨false, true, false, true⟩ (v + 8#64 + BitVec.ofNat 64 i)) with
      | none => simp [hc, ho] at h
      | some pu =>
        obtain ⟨p, u⟩ := pu
        simp [hc, ho] at h
        exact ⟨v, hv, i, hi, c, hc, p, u, ho, h⟩

variable {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs}

/-- The comparator's run hypothesis from the entry contract. -/
theorem hypOf {k : LinuxK} {s : State} {e : LArgs} (x : XL r e k s) :
    CertiFFI.Card.Rules.Release.Export.CalleeSummary.Hyp I0 hI0 Rat Words.invNoLs64 (Comparator.summary r.base ltbImg e.pa e.pb
      e.a.w0.toBitVec e.a.w1.toBitVec e.a.w2.toBitVec e.a.w3.toBitVec
      e.b.w0.toBitVec e.b.w1.toBitVec e.b.w2.toBitVec e.b.w3.toBitVec) s := by
  obtain ⟨a, b, pa, pb, ret⟩ := e
  obtain ⟨env, _, _, _, al, _, entry, sys, _⟩ := x
  have lr : s.regs.gpr[30] = ret := entry.x30
  simp only at entry al
  rw [← lr] at entry al
  exact Comparator.hyp_of_pre ⟨entry, sys, al⟩
    ((IsaWitness.Release.Export.SvebAbiView.abiView_pc s env.level).symm.trans entry.pc) env.pending

/-- The 35-cycle comparator run, as a first-return user path. -/
theorem firstOfRun {k : LinuxK} {s u : State} {e : LArgs} (x : XL r e k s)
    (run : RunG (UserCycle Rat Words.invNoLs64) 35 s u) (pcu : u.regs._PC = e.ret) :
    ∃ xs ks os, PathOf (user r.main) k s xs ks os k u ∧ xs.length = 35 ∧
      CardReturned e.ret u ∧ (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧
      ∀ (i : Nat) (h : i < xs.length), RunG (UserCycle Rat Words.invNoLs64) i s xs[i].pre ∧
        RunG (UserCycle Rat Words.invNoLs64) (i + 1) s xs[i].post := by
  obtain ⟨xs, ks, os, p, len, each⟩ := pathOfRun r.main k run x.env.level
  refine ⟨xs, ks, os, p, len, ⟨runG_end_el run x.env.level, pcu⟩, ?_, each⟩
  intro st mem ret
  obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp mem
  have hj : j < 35 := len ▸ hj'
  have pre := (each j hj').1
  obtain ⟨pc, -, -⟩ := Comparator.prefix_at (hypOf x) hj pre
  apply x.entry.retLine
  refine ⟨j, hj, ?_⟩
  rw [← ret.2, pc, x.entry.start]


/-- **CT0 (a)**: from every X pair, the first entry runs to its first return within 35 cycles,
and every such run has a partner from the second entry of the same length, with the same erased
observations and low-equal results. -/
theorem ct0Uninterrupted (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    (∃ xs t, UserFirst r.main k₁ s₁ e₁.ret xs t ∧ xs.length ≤ 35) ∧
    ∀ xs₁ t₁, UserFirst r.main k₁ s₁ e₁.ret xs₁ t₁ →
      ∃ xs₂ t₂, UserFirst r.main k₂ s₂ e₂.ret xs₂ t₂ ∧ xs₂.length = xs₁.length ∧
        IsaWitness.Std.TwoRun.SameObs IsaWitness.Std.Leak.eraseValue s₁ t₁ s₂ t₂ ∧
        IsaWitness.Std.TwoRun.Low (ct0Lab (limbSec e₁.pa e₁.pb s₁) 35) t₁ t₂ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨xs, ks, os, t, p, len, ret, first, -, -⟩ := lessThanBit r e₁ k₁ s₁ X.left.1
    exact ⟨xs, t, ⟨ks, os, p, ret, first⟩, len⟩
  · rintro xs₁ t₁ ⟨ks₁, os₁, p₁, r₁, f₁⟩
    have x₁ := X.left.1
    have x₂ := X.right.1
    obtain ⟨u₁, run₁⟩ := Comparator.run_exists (hypOf x₁) 35 (Nat.le_refl _)
    have ent₂ : CardEntryU e₂.a.w0.toBitVec e₂.a.w1.toBitVec e₂.a.w2.toBitVec e₂.a.w3.toBitVec
        e₂.b.w0.toBitVec e₂.b.w1.toBitVec e₂.b.w2.toBitVec e₂.b.w3.toBitVec
        (r.base + ltbOff) e₁.pa e₁.pb e₂.ret r.base ltbImg (OSWitness.Contract.userSide s₂) := by
      rw [X.pa, X.pb]; exact x₂.entry
    have sys₂ : CardEntryS (r.base + ltbOff) e₁.pa e₁.pb s₂ := by
      rw [X.pa, X.pb]; exact x₂.system
    have hsec := limbSec_eq_operand e₁.pa e₁.pb s₁
    have code : CodePAs (r.base + ltbOff) (EntryTransfer.operandPAs s₁ e₁.pa e₁.pb) s₁ := by
      rw [← hsec]; exact X.policy.1.code
    have low₀ : IsaWitness.Std.TwoRun.Low (ltbLab (r.base + ltbOff) e₁.pa e₁.pb
        (EntryTransfer.operandPAs s₁ e₁.pa e₁.pb) s₁.regs 0).lab s₁ s₂ := by
      rw [← hsec]; exact X.low
    have ws : WalkBase s₁.regs s₁ :=
      walkBase_pair (IsaWitness.Std.Leak.userContentOf_self s₁.regs).symm rfl rfl rfl
    have wt : WalkBase s₁.regs s₂ :=
      walkBase_pair X.content X.pstate.1.symm X.pstate.2.1.symm X.pstate.2.2.symm
    obtain ⟨-, slow, c₁, c₂⟩ := CT0EntryBridge.condA_pair I0 hI0 (real := Rat)
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean (I := I0) (hI := hI0))
      (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe (I := I0) (hI := hI0) Rat)
      x₁.entry ent₂ x₁.system sys₂ code x₁.left x₁.right x₁.env.pending x₂.env.pending ws wt low₀
    obtain ⟨u₂, run₂, obs, pcu₁, pcu₂, low35⟩ := CT0Close.ct0C_closed (r.base + ltbOff) e₁.pa e₁.pb
      _ s₁.regs s₁ s₂ u₁ slow c₁ c₂ X.content run₁
    have lr₁ : s₁.regs.gpr[30] = e₁.ret := x₁.entry.x30
    obtain ⟨xsR, ksR, osR, pR, lenR, retR, firstR, -⟩ := firstOfRun x₁ run₁ (pcu₁.trans lr₁)
    obtain ⟨eqx, eqt⟩ := first_unique p₁ r₁ f₁ pR retR firstR
    subst eqx eqt
    obtain ⟨xs₂, ks₂, os₂, p₂, len₂, ret₂, first₂, -⟩ :=
      firstOfRun x₂ run₂ (pcu₂.trans (pcu₁.trans (lr₁.trans X.ret)))
    refine ⟨xs₂, u₂, ⟨ks₂, os₂, p₂, ret₂, first₂⟩, len₂.trans lenR.symm, obs, ?_⟩
    rw [hsec]; exact low35

private theorem step4_ne (base : BitVec 64) {j : Nat} (_hj : j + 1 < 35) :
    base + BitVec.ofNat 64 (4 * (j + 1)) ≠ base + BitVec.ofNat 64 (4 * j) := by
  intro h
  have h'' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h''
  have hb := base.isLt
  omega

/-- Every step of a first-return reference path moves the PC: words 0–33 fall through to the
next word and word 34 returns to `x30`, which is off the code line. -/
theorem refMoves {k : LinuxK} {s z : State} {e : LArgs} (x : XL r e k s)
    {ps : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source}
    (p : PathOf (user r.main) k s ps ks os k z) (ret : CardReturned e.ret z)
    (first : ∀ st ∈ ps, ¬ CardReturned e.ret st.pre) :
    ∀ st ∈ ps, st.post.regs._PC ≠ st.pre.regs._PC := by
  have hyp := hypOf x
  obtain ⟨u, run⟩ := Comparator.run_exists hyp 35 (Nat.le_refl _)
  have lr : s.regs.gpr[30] = e.ret := x.entry.x30
  have pcu : u.regs._PC = e.ret := (Comparator.final_at hyp run).1.1.trans lr
  obtain ⟨xs, ks', os', pR, len, retR, firstR, each⟩ := firstOfRun x run pcu
  obtain ⟨rfl, -⟩ := first_unique p ret first pR retR firstR
  intro st mem
  obtain ⟨j, hj', hst⟩ := List.mem_iff_getElem.mp mem
  have hj : j < 35 := len ▸ hj'
  obtain ⟨pre, post⟩ := each j hj'
  rw [hst] at pre post
  have pcPre := (Comparator.prefix_at hyp hj pre).1
  by_cases hj' : j + 1 < 35
  · rw [(Comparator.prefix_at hyp hj' post).1, pcPre]
    exact step4_ne _ hj'
  · have j34 : j + 1 = 35 := by omega
    rw [j34] at post
    have pcPost : st.post.regs._PC = e.ret := (Comparator.final_at hyp post).1.1.trans lr
    rw [pcPost, pcPre]
    intro h
    apply x.entry.retLine
    refine ⟨j, hj, ?_⟩
    rw [h, x.entry.start]

/-- The reference path of a first return, indexed: its length is 35 and step `j` runs from the
comparator's state after `j` cycles to the one after `j + 1`. -/
theorem refIndexed {k : LinuxK} {s z : State} {e : LArgs} (x : XL r e k s)
    {ps : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source}
    (p : PathOf (user r.main) k s ps ks os k z) (ret : CardReturned e.ret z)
    (first : ∀ st ∈ ps, ¬ CardReturned e.ret st.pre) :
    ps.length = 35 ∧ ∀ (i : Nat) (h : i < ps.length),
      RunG (UserCycle Rat Words.invNoLs64) i s ps[i].pre ∧
        RunG (UserCycle Rat Words.invNoLs64) (i + 1) s ps[i].post := by
  have hyp := hypOf x
  obtain ⟨u, run⟩ := Comparator.run_exists hyp 35 (Nat.le_refl _)
  have lr : s.regs.gpr[30] = e.ret := x.entry.x30
  have pcu : u.regs._PC = e.ret := (Comparator.final_at hyp run).1.1.trans lr
  obtain ⟨xs, ks', os', pR, len, retR, firstR, each⟩ := firstOfRun x run pcu
  obtain ⟨rfl, -⟩ := first_unique p ret first pR retR firstR
  exact ⟨len, each⟩

/-- The PCs of a first-return reference path: the 35 words of the line, in order. -/
theorem refPCs {k : LinuxK} {s z : State} {e : LArgs} (x : XL r e k s)
    {ps : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source}
    (p : PathOf (user r.main) k s ps ks os k z) (ret : CardReturned e.ret z)
    (first : ∀ st ∈ ps, ¬ CardReturned e.ret st.pre) :
    ps.map (fun st => st.pre.regs._PC) =
      (List.range 35).map (fun j => ltbImg.start r.base + BitVec.ofNat 64 (4 * j)) := by
  obtain ⟨len, each⟩ := refIndexed x p ret first
  apply List.ext_getElem
  · simp [len]
  · intro i h₁ h₂
    have hi : i < ps.length := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range]
    exact (Comparator.prefix_at (hypOf x) (len ▸ hi) (each i hi).1).1

end Bridge

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
