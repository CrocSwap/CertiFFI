/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunB
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunBars
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.RunMTBar
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Std.MemModel.Export.InstructionData.Cat.AArch64

open IsaWitness.Std.MemModel.Bridge (runBars)
open IsaWitness.Std.MemModel.Conformance (RunEvB atomicStepOrderB)
open IsaWitness.Release.Export.MemModelRunB (SailRunB)
open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
public section
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRunB
open IsaWitness.Release.Export.MemModelRunB.SailRunB

open CertiFFI.Card.Rules.Std.MemModel.Bridge

open CertiFFI.Card.Rules.Std.MemModel.Conformance

open IsaWitness.Std.MemModel.Conformance.RunEvB

namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
set_option autoImplicit false
open IsaWitness.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRunB

/-- N-thread C2 conformance with barrier events read from the Sail logs (named premise). -/
@[expose] def ConformsRunMTBarSail (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop) : Prop :=
  ∀ R thr, ExecutesRun R thr →
    ∃ ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEvB R.toIface (runBars R.toBridge)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMTBar C.variant R.toIface thr (runBars R.toBridge) ex ∧
        Cat.Consistent C.variant ex ∧
        IsaWitness.Std.MemModel.Conformance.BlocksAtAtomicMTB C.variant R.toIface (runBars R.toBridge) ex

/-- The kernel writer protocol for a data read `rd` and an accepted counter write `ws` (named
kernel-side obligation). (1) Every write to `rd`'s location is an initial write or a kernel
(atomic-step) write. (2) Every kernel data write to `rd`'s location at or after `ws`'s step comes
after a counter write `ws'` with `ws` `co`-before `ws'` (the kernel makes the counter odd before
touching the data).
Discharge form (burn-5 r5 O5): clause (2) holds only for a counter write that CLOSES an update
(even value); for an odd `ws` it is false and the theorem is vacuous. The C4 discharge is
therefore "for every even-valued counter write `ws`, (2) holds", and the reader's parity check
supplies "`ws` even". Clause (1) should come from vvar being read-only at EL0. -/
@[expose] def WriterProtocol {R : HwRunTrace} {bars : Nat → List BarrierKind} (v : Variant)
    (ex : CandidateExec (RunEvB R bars)) (ws rd : RunEvB R bars) : Prop :=
  (∀ w, ex.W w → ex.locRel v w rd → w.stepIdx = none ∨ ¬ w.IsUser) ∧
  (∀ d, ex.W d → ex.locRel v d rd → ¬ d.IsUser →
    ∀ i j, ws.stepIdx = some i → d.stepIdx = some j → i ≤ j →
      ∃ ws', ex.Exp ws' ∧ ex.co ws ws' ∧ atomicStepOrderB R bars ws' d)

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
