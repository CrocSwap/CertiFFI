/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Runtime.Defs.Contracts
/-!
# The Lean heap premise, generic form (runtime-premise plan §5, S3.2). Definitions only.

`LeanHeapPremise` is ONE existential over a `HeapModel` (design §5, "one bundle"):
* `M` is sound for the layout;
* the allocation entry satisfies `AllocSmall M sz K` and the free entry `FreeSmallCtor M K`
  (`IsaWitness.Std.Cycle.Call.SatisfiesSafeW`, v2: universal first-return SAFETY only; reviewer-3
  R5 option (iv): the premise states partial correctness through the call, no liveness);
* ENTRY INTEGRITY, inside the same existential (burn-3 R2): at every card entry the Join presents,
  with the heap blocks its arguments point to, `Rep` holds with those blocks live.

Without the last conjunct the bundle is provable with `Rep := False`
(`Proofs.HeapNonVacuity.leanHeapPremise_of_noEntries`); with it, an entry whose argument block lies
in the image refutes the bundle (`not_leanHeapPremise_of_entry_in_image`).

Everything is a parameter here. The CLOSED proposition the premises.tsv row names
(`leanHeapPremiseM2`, R-F) instantiates every argument with a concrete Join definition; it is a
separate module, so that this generic form stays model-agnostic (C-generic).
-/
@[expose] public section
namespace CertiFFI.Generic.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
set_option autoImplicit false

/-- The Lean heap premise (design §5), generic in the step relation and every launch-record
input. `sz` is the allocation size the card uses (M2: 40); `K` the whole-tree stack bound (M2:
D-ALLOCSTACK's 8192); `Entries s blocks`: `s` is a card entry state of a real execution and
`blocks` the heap blocks its arguments point to. -/
def LeanHeapPremise {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallViewW → Nat → Prop)
    (Terminal : St → Prop) (L : Layout) (allocEntry freeEntry : VA) (sz K : Nat)
    (Entries : St → List (VA × Nat) → Prop) : Prop :=
  ∃ M : HeapModel, M.Sound L KW ∧
    SatisfiesSafeW step proj content KW Resv Terminal allocEntry (AllocSmall M sz K) ∧
    SatisfiesSafeW step proj content KW Resv Terminal freeEntry (FreeSmallCtor M K) ∧
    ∀ s blocks, Entries s blocks → ∃ h, M.Rep (proj s) h ∧ ∀ b ∈ blocks, b ∈ h.live

end CertiFFI.Generic.Runtime
end
