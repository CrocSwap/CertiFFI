/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Translation.AsyncCode
public import IsaWitness.Release.Export.Defs.CodeBytesKept
public import IsaWitness.Release.Export.Defs.WalkBytesKept
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
public import IsaWitness.Cycle.Interface.StateFacts

open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section

/-! # User Lane L3A (M8): `AsyncCode` — `WalkBytesKept` and `CodeBytesKept` locality lemmas -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

theorem wordFetch357S_of_local [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (regs : t.regs = s.regs) (walk : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) (hw : WordFetch357S s c acc) :
    WordFetch357S t c acc := by
  intro alt ha pa a g p ok
  rw [regs, walk.walk] at ha
  rw [code.word ha ok]
  exact hw alt ha pa a g p ok

end CertiFFI.Card.Execution.Proof.Translation
