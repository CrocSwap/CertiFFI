/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0Mid
public import CertiFFI.Generic.Card.LessThanBit.Progress

/-! # CT0AsmRun: ct0V_of_words chain label ltbL (x30 = g before each word, PC = g after), hup, hprog

`card_mid_step` / `card_mid_start` with `SecKept` discharged by `CT0SecKept.secKept` (launch-1). -/

@[expose] public section
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Generic.Card.LessThanBit.CT0Step
namespace CertiFFI.Generic.Card.LessThanBit.CT0AsmRun
open CertiFFI.Generic.Card.LessThanBit.CT0Mid
open CertiFFI.Generic.Card.LessThanBit CT0Run CT0Scope CT0CenLocs
open CT0SecKept

section Mid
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
  [hSF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
set_option linter.unusedSectionVars false

/-! ## `x30` along the chain -/

omit hCL hS4 hP hClean hDraws in
theorem step_x30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (g : Rs) :
    (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x30 = g.x30 := by
  unfold step; split <;> rfl

omit hCL hS4 hP hClean hDraws in
theorem run_x30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) :
    (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x30 = g0.x30 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_x30 a0 a1 a2 a3 b0 b1 b2 b3 k _).trans ih

/-- A card body cycle keeps `x30` (no card word writes it). -/
theorem x30_keep (base pa pb : BitVec 64) (r0 : Regs) (k : Nat) (hk : k < 34) (s t : State)
    (hCI : CardInv I hI (real := real) base pa pb k s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k)) (hW : WalkBaseM r0 s)
    (hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs) (hc : UserCycle real Words.invNoLs64 s t) :
    t.regs.gpr[30] = s.regs.gpr[30] := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, h0, h1, hout, hx, hI', hX⟩ := hCI
  subst h0 h1
  obtain ⟨-, ⟨hI2, -⟩, -⟩ := step_coreM' I hI hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 base g0 r0 hout hx k hk s t ⟨hI', hX⟩ hpc hW hq hc
  have e1 := congrArg Rs.x30 hI2.1
  have e0 := congrArg Rs.x30 hI'.1
  show (track t.regs.gpr).x30 = (track s.regs.gpr).x30
  rw [e1, e0, run_x30, run_x30]

/-! ## The chain label -/

omit hCL hS4 hP hClean hDraws in
/-- `ltbM k`'s cycle-start facts, at `k = 0` and after. -/
theorem ltbM_start {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {k : Nat} {s : State}
    (hM : (ltbM I hI (real := real) base pa pb sec r0 k).sinv s) :
    s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ CardInv I hI (real := real) base pa pb k s ∧
      WalkBaseM r0 s ∧ IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs := by
  unfold ltbM at hM
  dsimp only at hM
  split at hM
  · subst_vars
    exact ⟨hM.1.1, hM.2.1, walkBaseM_of hM.1.2.2.1, hM.1.2.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩

/-- **The CT0T6 chain label** (`ct0V_of_words`'s `L`): `ltbM k` with `x30 = g` before each word,
`PC = g` after the last. -/
noncomputable def ltbL (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (g : BitVec 64)
    (k : Nat) : SLab where
  lab := (ltbM I hI (real := real) base pa pb sec r0 k).lab
  sinv := fun s => if k < 35 then (ltbM I hI (real := real) base pa pb sec r0 k).sinv s ∧
      s.regs.gpr[30] = g
    else s.regs._PC = g

/-- **`hup`** at the card's chain label. -/
theorem ltbL_up (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (g : BitVec 64) :
    ∀ k, k < 35 → ∀ s t, (ltbL I hI (real := real) base pa pb sec r0 g k).sinv s →
      UserCycle real Words.invNoLs64 s t →
      (ltbL I hI (real := real) base pa pb sec r0 g (k + 1)).sinv t := by
  intro k hk s t hs hc
  simp only [ltbL, if_pos hk] at hs
  obtain ⟨hM, hg⟩ := hs
  obtain ⟨hpc, hCI, hW, hq⟩ := ltbM_start I hI hM
  by_cases h34 : k = 34
  · subst h34
    simp only [ltbL, if_neg (by decide : ¬ (34 + 1 < 35))]
    have hM' : CardMid I hI (real := real) base pa pb r0 sec 34 s := hM
    rw [card_mid_ret I hI hCL hS4 hP hClean hDraws base pa pb r0 sec s t hM' hc, hg]
  · have hk' : k + 1 < 35 := by omega
    simp only [ltbL, if_pos hk']
    refine ⟨?_, (x30_keep I hI hCL hS4 hP hClean hDraws base pa pb r0 k (by omega) s t hCI hpc hW
      hq hc).trans hg⟩
    show CardMid I hI (real := real) base pa pb r0 sec (k + 1) t
    by_cases h0 : k = 0
    · subst h0
      exact card_mid_startK I hI hCL hS4 hP hClean hDraws base pa pb sec r0 s t hM.1 hM.2 hc
    · have hM' : CardMid I hI (real := real) base pa pb r0 sec k s := by
        unfold ltbM at hM; dsimp only at hM; rw [if_neg h0] at hM; exact hM
      exact card_mid_stepK I hI hCL hS4 hP hClean hDraws base pa pb r0 sec k (by omega) s t hM' hc

/-- **`hprog`** at the card's chain label. -/
theorem ltbL_prog (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (g : BitVec 64) :
    ∀ k, k < 35 → ∀ s, (ltbL I hI (real := real) base pa pb sec r0 g k).sinv s →
      ∃ t, UserCycle real Words.invNoLs64 s t := by
  intro k hk s hs
  simp only [ltbL, if_pos hk] at hs
  obtain ⟨hpc, hCI, -, hq⟩ := ltbM_start I hI hs.1
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, hout, -, hI', -⟩ := hCI
  exact Progress.progress I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 base g0.x30
    (fun _ => True) hS4 hout _ s ⟨k, hk, hpc⟩ rfl (Or.inl ⟨k, hk, hpc, hI'⟩) hq

end Mid

end CertiFFI.Generic.Card.LessThanBit.CT0AsmRun
