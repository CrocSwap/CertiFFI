module
public import CertiFFI.Generic.Card.LessThanBit
public import CertiFFI.Generic.Card.LessThanBit.FrameSteps
/-! # CertiFFI.Generic.Card.LessThanBit.Frame

Frame at return (Doug, boss 190554Z), per card cycle. The card writes only `WriteSet` = X0,
X8-X14: every cycle keeps the other general registers (`GprKept`) and the user registers
(`UserKept`: `SP_EL0`, EL, NZCV, the low 128 bits of each `Z`). `frameAll`: word `k < 35`'s cycle
from `Inv k` keeps `RegFrame`. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

/-- The card's write set: X0, X8-X14. -/
def WriteSet : List Nat := [0, 8, 9, 10, 11, 12, 13, 14]

/-- `B`'s general registers outside `WriteSet` are `A`'s. -/
def GprKept (A B : Regs) : Prop :=
  ∀ (i : Nat) (h : i < 31), i ∉ WriteSet → B.gpr[i] = A.gpr[i]

theorem gprKept_refl (A : Regs) : GprKept A A := fun _ _ _ => rfl

theorem gprKept_trans {A B C : Regs} (h1 : GprKept A B) (h2 : GprKept B C) : GprKept A C :=
  fun i hi hn => (h2 i hi hn).trans (h1 i hi hn)

theorem gprKept_set {A B : Regs} (d : Nat) (v : BitVec 64) (hd : d ∈ WriteSet)
    (h : B.gpr = A.gpr.setIfInBounds d v) : GprKept A B := by
  intro i hi hn
  have hne : d ≠ i := fun e => hn (e ▸ hd)
  rw [h]
  simp [Vector.getElem_setIfInBounds, hne]

theorem gprKept_set2 {A B : Regs} (d1 d2 : Nat) (v1 v2 : BitVec 64) (hd1 : d1 ∈ WriteSet)
    (hd2 : d2 ∈ WriteSet) (h : B.gpr = (A.gpr.setIfInBounds d1 v1).setIfInBounds d2 v2) :
    GprKept A B := by
  intro i hi hn
  have hne1 : d1 ≠ i := fun e => hn (e ▸ hd1)
  have hne2 : d2 ≠ i := fun e => hn (e ▸ hd2)
  rw [h]
  simp [Vector.getElem_setIfInBounds, hne1, hne2]

/-- The card's register frame: `GprKept` and `UserKept`. -/
def RegFrame (A B : Regs) : Prop := GprKept A B ∧ UserKept A B

theorem regFrame_refl (A : Regs) : RegFrame A A := ⟨gprKept_refl A, userKept_refl A⟩

theorem regFrame_trans {A B C : Regs} (h1 : RegFrame A B) (h2 : RegFrame B C) : RegFrame A C :=
  ⟨gprKept_trans h1.1 h2.1, userKept_trans h1.2 h2.2⟩

theorem regFrame_of_eq {A B : Regs} (h : B = A) : RegFrame A B := h ▸ regFrame_refl A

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


/-- Word 0's cycle keeps the register frame. -/
theorem frame0 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 0 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b0 b1 hsite hend
  have hu := ldp_userR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b0 b1 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 1's cycle keeps the register frame. -/
theorem frame1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 1 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 1) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a0 a1 hsite hend
  have hu := ldp_userR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a0 a1 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 2's cycle keeps the register frame. -/
theorem frame2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 2 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 2) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step2 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user2 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 3's cycle keeps the register frame. -/
theorem frame3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 3 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 3) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step3 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user3 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 4's cycle keeps the register frame. -/
theorem frame4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 4 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 4) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step4 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user4 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 5's cycle keeps the register frame. -/
theorem frame5 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 5 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 5) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step5 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user5 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 6's cycle keeps the register frame. -/
theorem frame6 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 6 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 6) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step6 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user6 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 7's cycle keeps the register frame. -/
theorem frame7 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 7 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 7) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step7 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user7 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 8's cycle keeps the register frame. -/
theorem frame8 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 8 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 8) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step8 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user8 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 9's cycle keeps the register frame. -/
theorem frame9 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 9 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 9) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step9 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user9 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 10's cycle keeps the register frame. -/
theorem frame10 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 10 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 10) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step10 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user10 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 11's cycle keeps the register frame. -/
theorem frame11 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 11 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 11) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step11 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user11 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 12's cycle keeps the register frame. -/
theorem frame12 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 12 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 12) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a2 a3 hsite hend
  have hu := ldp_userR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a2 a3 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 13's cycle keeps the register frame. -/
theorem frame13 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 13 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 13) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step13 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user13 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 14's cycle keeps the register frame. -/
theorem frame14 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 14 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 14) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step14 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user14 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 15's cycle keeps the register frame. -/
theorem frame15 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 15 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 15) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b2 b3 hsite hend
  have hu := ldp_userR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b2 b3 hsite hend
  exact ⟨gprKept_set2 _ _ _ _ (by decide) (by decide) hg, hu⟩

/-- Word 16's cycle keeps the register frame. -/
theorem frame16 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 16 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 16) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step16 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user16 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 17's cycle keeps the register frame. -/
theorem frame17 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 17 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 17) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step17 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user17 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 18's cycle keeps the register frame. -/
theorem frame18 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 18 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 18) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step18 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user18 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 19's cycle keeps the register frame. -/
theorem frame19 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 19 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 19) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step19 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user19 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 20's cycle keeps the register frame. -/
theorem frame20 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 20 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 20) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step20 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user20 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 21's cycle keeps the register frame. -/
theorem frame21 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 21 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 21) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step21 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user21 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 22's cycle keeps the register frame. -/
theorem frame22 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 22 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 22) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step22 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user22 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 23's cycle keeps the register frame. -/
theorem frame23 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 23 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 23) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step23 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user23 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 24's cycle keeps the register frame. -/
theorem frame24 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 24 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 24) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step24 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user24 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 25's cycle keeps the register frame. -/
theorem frame25 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 25 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 25) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step25 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user25 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 26's cycle keeps the register frame. -/
theorem frame26 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 26 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 26) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step26 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user26 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 27's cycle keeps the register frame. -/
theorem frame27 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 27 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 27) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step27 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user27 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 28's cycle keeps the register frame. -/
theorem frame28 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 28 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step28 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user28 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 29's cycle keeps the register frame. -/
theorem frame29 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 29 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 29) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step29 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user29 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 30's cycle keeps the register frame. -/
theorem frame30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 30 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 30) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step30 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user30 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 31's cycle keeps the register frame. -/
theorem frame31 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 31 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 31) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step31 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user31 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 32's cycle keeps the register frame. -/
theorem frame32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 32 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 32) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step32 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user32 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 33's cycle keeps the register frame. -/
theorem frame33 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 33 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 33) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hg⟩ := Steps.step33 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  have hu := Steps.user33 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact ⟨gprKept_set _ _ (by decide) hg, hu⟩

/-- Word 34 (`ret`)'s cycle keeps the register frame. -/
theorem frame34 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 34 s)
    (hcyc : UserCycle real inv s t) : RegFrame s.regs t.regs := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, ⟨hreach, hlow⟩, -⟩ := hI0
  have hend := kit_hend_of (w := words 34) H hcs hWR hRS hcyc.1
  obtain ⟨-, hg, -⟩ := ret_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc _ hf (by decide +kernel)
    ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hend
  have hu := ret_user_K I hI hCL hS4 hP hClean hDraws H hcyc _ hf (by decide +kernel)
    ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hel hend
  exact ⟨fun i hi _ => by rw [hg]; rfl, hu⟩

/-- **Every card cycle keeps the register frame** (word `k < 35`, from `Inv k`). -/
theorem frameAll (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : ∀ (k : Nat), k < 35 →
    ∀ (s t : State), Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      UserCycle real inv s t → RegFrame s.regs t.regs
  | 0, _ => frame0 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 1, _ => frame1 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 2, _ => frame2 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 3, _ => frame3 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 4, _ => frame4 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 5, _ => frame5 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 6, _ => frame6 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 7, _ => frame7 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 8, _ => frame8 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 9, _ => frame9 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 10, _ => frame10 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 11, _ => frame11 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 12, _ => frame12 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 13, _ => frame13 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 14, _ => frame14 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 15, _ => frame15 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 16, _ => frame16 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 17, _ => frame17 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 18, _ => frame18 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 19, _ => frame19 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 20, _ => frame20 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 21, _ => frame21 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 22, _ => frame22 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 23, _ => frame23 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 24, _ => frame24 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 25, _ => frame25 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 26, _ => frame26 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 27, _ => frame27 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 28, _ => frame28 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 29, _ => frame29 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 30, _ => frame30 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 31, _ => frame31 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 32, _ => frame32 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 33, _ => frame33 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 34, _ => frame34 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | n + 35, h => absurd h (by omega)

end CertiFFI.Generic.Card.LessThanBit
