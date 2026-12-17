module
public import {CARD}
public import {CARD}.FrameSteps
/-! # {CARD}.Frame

{DOC} -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b

namespace {CARD}
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

/-- The card's write set: {WSDOC}. -/
def WriteSet : List Nat := {WS}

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


