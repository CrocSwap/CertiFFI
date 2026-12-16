module
public import CertiFFI.Generic.Card.LessThanBit.Steps
/-! # CertiFFI.Generic.Card.LessThanBit.Body

The 34 body steps: PC + 4 and the tracked registers advance. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
  (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
include hCL hS4 hP hClean hDraws hpure
/-- Body step 0. -/
theorem body0 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 0 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (0 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure (by decide +kernel) (by decide +kernel) b0 b1 hsite hend
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (0 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 0 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 0) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 1. -/
theorem body1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 1 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (1 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 1) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure (by decide +kernel) (by decide +kernel) a0 a1 hsite hend
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (1 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 1 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 1) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 2. -/
theorem body2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 2 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (2 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 2) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step2 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (2 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 2 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 2) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 3. -/
theorem body3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 3 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (3 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 3) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step3 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (3 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 3 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 3) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 4. -/
theorem body4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 4 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (4 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 4) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step4 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (4 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 4 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 4) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 5. -/
theorem body5 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 5 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (5 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 5) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step5 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (5 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 5 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 5) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 6. -/
theorem body6 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 6 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (6 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 6) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step6 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (6 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 6 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 6) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 7. -/
theorem body7 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 7 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (7 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 7) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step7 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (7 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 7 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 7) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 8. -/
theorem body8 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 8 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (8 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 8) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step8 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (8 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 8 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 8) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 9. -/
theorem body9 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 9 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (9 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 9) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step9 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (9 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 9 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 9) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 10. -/
theorem body10 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 10 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (10 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 10) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step10 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (10 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 10 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 10) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 11. -/
theorem body11 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 11 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (11 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 11) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step11 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (11 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 11 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 11) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 12. -/
theorem body12 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 12 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (12 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 12) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure (by decide +kernel) (by decide +kernel) a2 a3 hsite hend
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (12 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 12 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 12) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 13. -/
theorem body13 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 13 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (13 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 13) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step13 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (13 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 13 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 13) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 14. -/
theorem body14 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 14 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (14 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 14) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step14 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (14 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 14 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 14) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 15. -/
theorem body15 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 15 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (15 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 15) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ := ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure (by decide +kernel) (by decide +kernel) b2 b3 hsite hend
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (15 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 15 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 15) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 16. -/
theorem body16 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 16 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (16 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 16) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step16 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (16 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 16 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 16) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 17. -/
theorem body17 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 17 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (17 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 17) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step17 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (17 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 17 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 17) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 18. -/
theorem body18 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 18 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (18 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 18) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step18 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (18 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 18 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 18) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 19. -/
theorem body19 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 19 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (19 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 19) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step19 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (19 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 19 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 19) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 20. -/
theorem body20 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 20 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (20 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 20) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step20 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (20 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 20 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 20) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 21. -/
theorem body21 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 21 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (21 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 21) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step21 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (21 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 21 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 21) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 22. -/
theorem body22 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 22 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (22 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 22) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step22 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (22 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 22 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 22) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 23. -/
theorem body23 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 23 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (23 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 23) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step23 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (23 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 23 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 23) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 24. -/
theorem body24 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 24 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (24 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 24) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step24 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (24 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 24 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 24) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 25. -/
theorem body25 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 25 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (25 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 25) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step25 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (25 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 25 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 25) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 26. -/
theorem body26 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 26 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (26 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 26) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step26 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (26 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 26 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 26) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 27. -/
theorem body27 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 27 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (27 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 27) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step27 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (27 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 27 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 27) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 28. -/
theorem body28 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 28 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (28 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step28 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (28 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 28 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 28) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 29. -/
theorem body29 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 29 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (29 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 29) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step29 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (29 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 29 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 29) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 30. -/
theorem body30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 30 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (30 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 30) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step30 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (30 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 30 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 30) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 31. -/
theorem body31 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 31 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (31 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 31) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step31 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (31 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 31 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 31) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 32. -/
theorem body32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 32 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (32 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 32) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step32 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (32 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 32 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 32) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

/-- Body step 33. -/
theorem body33 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 33 s) (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (33 + 1) := by
  obtain ⟨htr, c0, acc, sF0, H, hcs, hWR, hRS, hf, hel, hsite⟩ := hI0
  have hend := kit_hend_of (w := words 33) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, hpc, _, hg⟩ := Steps.step33 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    (kit_hfw_of_fetch hf) hsite hend rfl
  refine ⟨hpc, ?_⟩
  rw [hg, show run a0 a1 a2 a3 b0 b1 b2 b3 g0 (33 + 1) = step a0 a1 a2 a3 b0 b1 b2 b3 33 (run a0 a1 a2 a3 b0 b1 b2 b3 g0 33) from rfl, ← htr]
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  simp [hsg, track, step, Vector.getElem_setIfInBounds]

end CertiFFI.Generic.Card.LessThanBit
