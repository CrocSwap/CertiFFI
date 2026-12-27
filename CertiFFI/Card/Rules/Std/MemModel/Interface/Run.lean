/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunFacts
public import IsaWitness.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.Thread

/-!
# Thin Foundational Interface for Run-Level Memory Conformance (Option B, B2, Rule 7)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629) so both
`IsaWitness.Std.MemModel.Conformance` and `IsaWitness.Std.MemModel.Bridge.*` can share
`AtomicAgent`, `HwRunStep`, `HwRunTrace`, `RunChainObligation`, `OSAtomicObligation`,
and the Option B multi-agent run-level interface (`RunEv`, `RealizesRunV2`,
`ConformsRunV2`, `boundaryOrder`, `BlocksAtBoundaries`, `ConformsRunV2B`).

Guards (reviewer-2, `docs/memmodel/O-LINUX-B.md`):
* `RealizesRunV2` leaves BOTH `rf` and `co` existential (constrained only by `WellFormed`
  and init-write minimality, never pre-fixed to linearized order).
* Each atomic step `i` gets its own `tid := some (i.val + 1)` (distinct from user `tid = 0`
  and from every other atomic step `j ≠ i`), so cross-step communication involving any atomic
  step is external (`ext`, hence in `Cat.obs ⊆ Cat.ob`).
* `BlocksAtBoundaries` is `Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrder R)))`:
  `Cat.ob` is acyclic together with step-boundary order for external atomic writes (satisfiable
  even when steps touch unrelated addresses, unlike requiring `Cat.ob` to contain `boundaryOrder`).
-/

open IsaWitness.Std.MemModel.Conformance (RealizesRunV2 RunEv)
open IsaWitness.Std.MemModel.Conformance (AtomicAgent HwRunStep HwRunTrace)
namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- Multi-agent run-level C2 conformance (Option B, named premise): every executed run `R` has a
`Cat.Consistent` multi-agent realizing execution `ex`. -/
def ConformsRunV2 (C : ChipMemConfig) (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∃ ex : CandidateExec (RunEv R),
      RealizesRunV2 C.variant R ex ∧ Cat.Consistent C.variant ex

end
end CertiFFI.Card.Rules.Std.MemModel.Conformance
