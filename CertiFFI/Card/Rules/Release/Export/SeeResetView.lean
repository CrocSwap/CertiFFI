/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InterruptView
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView

/-!
# [X] The EL0 views at the SEE-reset state (export)

`seeReset` (the cycle start) writes only `SEE`, which is not a translation-control location
(`Irq.cfgAt_seeReset`), and keeps memory. So the EL0 read byte, the EL0 fetch translation, and the
code-bytes predicate `CodeAtPC` agree at `s` and `seeReset s`. For cards that state entry facts on
the run state and the cycle-start facts at `seeReset s` (example `Entry`).
-/

open IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SeeResetView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.CodeFetchView

public section
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem el0ReadByte?_seeReset (s : State) (va : BitVec 64) :
    el0ReadByte? (seeReset s) va = el0ReadByte? s va := by
  simp only [el0ReadByte?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

theorem el0FetchPA?_seeReset (s : State) (va : BitVec 64) :
    el0FetchPA? (seeReset s) va = el0FetchPA? s va := by
  simp only [el0FetchPA?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

/-- Code bytes in the EL0 views at `s` are code bytes at the cycle start `seeReset s`. -/
theorem codeAtPC_seeReset {s : State} {pc : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    (h : CodeAtPC s pc b0 b1 b2 b3) : CodeAtPC (seeReset s) pc b0 b1 b2 b3 := by
  simp only [CodeAtPC, el0ReadByte?_seeReset, el0FetchPA?_seeReset]
  exact h

end

end CertiFFI.Card.Rules.Release.Export.SeeResetView
