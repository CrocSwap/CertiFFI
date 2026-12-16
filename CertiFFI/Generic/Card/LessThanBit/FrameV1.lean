module
public import CertiFFI.Generic.Card.LessThanBit.Frame
public import CertiFFI.Generic.Card.LessThanBit.FrameStepsV1
/-! # CertiFFI.Generic.Card.LessThanBit.FrameV1

The frame per card cycle at CardFrame `PreservedV1` strength: `RegFrameV1` = `GprKept` (outside
`WriteSet`) and `UserKeptV1`. `frameV1All`: word `k < 35`'s cycle from `Inv k` keeps `RegFrameV1`. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

/-- The card's register frame at `PreservedV1` strength: `GprKept` and `UserKeptV1`. -/
def RegFrameV1 (A B : Regs) : Prop := GprKept A B ∧ UserKeptV1 A B

theorem regFrameV1_refl (A : Regs) : RegFrameV1 A A := ⟨gprKept_refl A, userKeptV1_refl A⟩

theorem regFrameV1_trans {A B C : Regs} (h1 : RegFrameV1 A B) (h2 : RegFrameV1 B C) :
    RegFrameV1 A C :=
  ⟨gprKept_trans h1.1 h2.1, userKeptV1_trans h1.2 h2.2⟩

/-- `RegFrameV1` gives `RegFrame`. -/
theorem regFrame_of_v1 {A B : Regs} (h : RegFrameV1 A B) : RegFrame A B := ⟨h.1, h.2.1⟩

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
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws


/-- Word 0's cycle keeps `RegFrameV1`. -/
theorem frameV1_0 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 0 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b0 b1 hsite hend
  have hu := ldp_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b0 b1 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 1's cycle keeps `RegFrameV1`. -/
theorem frameV1_1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 1 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 1) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a0 a1 hsite hend
  have hu := ldp_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a0 a1 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 2's cycle keeps `RegFrameV1`. -/
theorem frameV1_2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 2 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 2) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step2 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_2 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 3's cycle keeps `RegFrameV1`. -/
theorem frameV1_3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 3 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 3) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step3 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_3 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 4's cycle keeps `RegFrameV1`. -/
theorem frameV1_4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 4 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 4) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step4 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_4 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 5's cycle keeps `RegFrameV1`. -/
theorem frameV1_5 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 5 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 5) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step5 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_5 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 6's cycle keeps `RegFrameV1`. -/
theorem frameV1_6 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 6 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 6) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step6 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_6 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 7's cycle keeps `RegFrameV1`. -/
theorem frameV1_7 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 7 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 7) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step7 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_7 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 8's cycle keeps `RegFrameV1`. -/
theorem frameV1_8 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 8 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 8) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step8 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_8 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 9's cycle keeps `RegFrameV1`. -/
theorem frameV1_9 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 9 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 9) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step9 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_9 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 10's cycle keeps `RegFrameV1`. -/
theorem frameV1_10 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 10 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 10) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step10 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_10 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 11's cycle keeps `RegFrameV1`. -/
theorem frameV1_11 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 11 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 11) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step11 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_11 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 12's cycle keeps `RegFrameV1`. -/
theorem frameV1_12 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 12 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 12) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a2 a3 hsite hend
  have hu := ldp_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a2 a3 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 13's cycle keeps `RegFrameV1`. -/
theorem frameV1_13 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 13 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 13) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step13 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_13 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 14's cycle keeps `RegFrameV1`. -/
theorem frameV1_14 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 14 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 14) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step14 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_14 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 15's cycle keeps `RegFrameV1`. -/
theorem frameV1_15 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 15 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 15) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b2 b3 hsite hend
  have hu := ldp_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b2 b3 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 16's cycle keeps `RegFrameV1`. -/
theorem frameV1_16 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 16 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 16) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step16 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_16 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 17's cycle keeps `RegFrameV1`. -/
theorem frameV1_17 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 17 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 17) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step17 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_17 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 18's cycle keeps `RegFrameV1`. -/
theorem frameV1_18 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 18 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 18) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step18 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_18 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 19's cycle keeps `RegFrameV1`. -/
theorem frameV1_19 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 19 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 19) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step19 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_19 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 20's cycle keeps `RegFrameV1`. -/
theorem frameV1_20 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 20 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 20) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step20 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_20 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 21's cycle keeps `RegFrameV1`. -/
theorem frameV1_21 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 21 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 21) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step21 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_21 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 22's cycle keeps `RegFrameV1`. -/
theorem frameV1_22 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 22 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 22) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step22 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_22 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 23's cycle keeps `RegFrameV1`. -/
theorem frameV1_23 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 23 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 23) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step23 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_23 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 24's cycle keeps `RegFrameV1`. -/
theorem frameV1_24 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 24 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 24) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step24 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_24 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 25's cycle keeps `RegFrameV1`. -/
theorem frameV1_25 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 25 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 25) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step25 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_25 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 26's cycle keeps `RegFrameV1`. -/
theorem frameV1_26 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 26 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 26) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step26 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_26 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 27's cycle keeps `RegFrameV1`. -/
theorem frameV1_27 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 27 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 27) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step27 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_27 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 28's cycle keeps `RegFrameV1`. -/
theorem frameV1_28 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 28 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step28 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_28 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 29's cycle keeps `RegFrameV1`. -/
theorem frameV1_29 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 29 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 29) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step29 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_29 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 30's cycle keeps `RegFrameV1`. -/
theorem frameV1_30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 30 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 30) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step30 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_30 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 31's cycle keeps `RegFrameV1`. -/
theorem frameV1_31 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 31 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 31) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step31 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_31 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 32's cycle keeps `RegFrameV1`. -/
theorem frameV1_32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 32 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 32) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step32 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_32 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 33's cycle keeps `RegFrameV1`. -/
theorem frameV1_33 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 33 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 33) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step33 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.userV1_33 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 34 (`ret`)'s cycle keeps `RegFrameV1`. -/
theorem frameV1_34 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 34 s)
    (hcyc : UserCycle real inv s t) : RegFrameV1 s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, ⟨hreach, hlow⟩, -⟩ := hI0
  have hend := kit_hend_of (w := words 34) H hcs hWR hRS hcyc.1
  obtain ⟨-, hg, -⟩ := ret_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc _ hf (by decide +kernel)
    ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hend
  have hu := ret_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc _ hf (by decide +kernel)
    ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hel hend
  exact ⟨fun i hi _ => by rw [hg]; rfl, hu⟩

/-- **Every card cycle keeps `RegFrameV1`** (word `k < 35`, from `Inv k`). -/
theorem frameV1All (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : ∀ (k : Nat), k < 35 →
    ∀ (s t : State), Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      UserCycle real inv s t → RegFrameV1 s.regs t.regs
  | 0, _ => frameV1_0 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 1, _ => frameV1_1 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 2, _ => frameV1_2 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 3, _ => frameV1_3 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 4, _ => frameV1_4 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 5, _ => frameV1_5 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 6, _ => frameV1_6 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 7, _ => frameV1_7 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 8, _ => frameV1_8 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 9, _ => frameV1_9 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 10, _ => frameV1_10 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 11, _ => frameV1_11 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 12, _ => frameV1_12 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 13, _ => frameV1_13 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 14, _ => frameV1_14 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 15, _ => frameV1_15 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 16, _ => frameV1_16 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 17, _ => frameV1_17 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 18, _ => frameV1_18 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 19, _ => frameV1_19 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 20, _ => frameV1_20 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 21, _ => frameV1_21 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 22, _ => frameV1_22 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 23, _ => frameV1_23 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 24, _ => frameV1_24 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 25, _ => frameV1_25 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 26, _ => frameV1_26 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 27, _ => frameV1_27 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 28, _ => frameV1_28 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 29, _ => frameV1_29 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 30, _ => frameV1_30 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 31, _ => frameV1_31 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 32, _ => frameV1_32 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 33, _ => frameV1_33 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 34, _ => frameV1_34 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | n + 35, h => absurd h (by omega)

end CertiFFI.Generic.Card.LessThanBit
