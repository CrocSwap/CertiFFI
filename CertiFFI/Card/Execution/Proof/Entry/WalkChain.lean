/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Translation.AsyncCode

open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Translation
open CertiFFI.Card.Execution.Proof.Translation
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  {s t u : State} {va : BitVec 64} {acc acc' : AccessDescriptor} {c : Cfg}

theorem walkBytesKept_trans (h : WalkBytesKept s t va acc c)
    (eq : accessOf acc' true = accessOf acc true)
    (k : WalkBytesKept t u va acc' c) : WalkBytesKept s u va acc c := by
  intro a ha i hi
  have hb : a ∈ (translate c (memOf t) (accessOf acc' true) va).reads := by
    rw [eq, h.walk]
    exact ha
  exact (k a hb i hi).trans (h a ha i hi)

theorem walkBytesKept_reverse (h : WalkBytesKept s t va acc c)
    (eq : accessOf acc' true = accessOf acc true) : WalkBytesKept t s va acc' c := by
  intro a ha i hi
  rw [eq, h.walk] at ha
  exact (h a ha i hi).symm

theorem codeBytesKept_trans (h : CodeBytesKept s t c acc) (k : CodeBytesKept t u c acc')
    (walk : WalkBytesKept s t s.regs._PC acc c) (pc : t.regs._PC = s.regs._PC)
    (eq : accessOf acc' true = accessOf acc true) : CodeBytesKept s u c acc := by
  intro alt ha pa a g p ok i hi
  have hb : alt ∈ (translate c (memOf t) (accessOf acc' true) t.regs._PC).alts := by
    rw [pc, eq, walk.walk]
    exact ha
  exact (k alt hb pa a g p ok i hi).trans (h alt ha pa a g p ok i hi)

theorem codeBytesKept_reverse (h : CodeBytesKept s t c acc)
    (walk : WalkBytesKept s t s.regs._PC acc c) (pc : t.regs._PC = s.regs._PC)
    (eq : accessOf acc' true = accessOf acc true) : CodeBytesKept t s c acc' := by
  intro alt ha pa a g p ok i hi
  rw [pc, eq, walk.walk] at ha
  exact (h alt ha pa a g p ok i hi).symm

end CertiFFI.Card.Execution.Proof.Entry
