/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.Locs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun

/-!
# `Release.Export.SvebStepHyps`: discharging the step lemmas' cycle hypotheses (D1746; M1b B1)

The step lemmas (`SvebRegFormStep`, `SvebLdpRead`, `SvebRetStep`) take two cycle facts as
hypotheses; both follow from facts a card already has (reviewer-2 LOW-1):
- `hend_of`: their `hend` at `endFp := InstrFrame.endFp`, from l6-prove's `InstrFrame.endAgree`
  (M1a P5-1) under S3's cycle-start hypotheses and the cycle's `__TopLevel` run;
- `hfw_of_fetch`: their `hfw` (every A64 fetch result at the PC is `w`) from one fetch equation, by
  determinism of the model.
`hpure` is `Forms.Kit.Draws.pure_AccessDescriptor`. `hP`, `hClean` and `hDraws` are release facts
(the release chain supplies them at `s3Canon`), not card facts.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- `hfw` from a single fetch equation. -/
theorem hfw_of_fetch {s sF0 : State} {w : BitVec 32}
    (hf : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF0) :
    ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w := by
  intro w' sF h
  rw [hf] at h
  cases h
  rfl

variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

/-- `hend` at `InstrFrame.endFp` from `InstrFrame.endAgree`. -/
theorem hend_of {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s)
    (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  intro sX sExec sMid d cs hform hr hmid
  obtain ⟨sF, drawn, hre⟩ := hr
  exact InstrFrame.endAgree H hcs hWR hRS hrun hre hform hmid

end CertiFFI.Card.Rules.Release.Export.SvebM1b
