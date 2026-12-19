/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.Contracts
public import CertiFFI.Card.Rules.Release.Export.CallRule
/-!
# The Lean heap premise, generic form (runtime-premise plan §5, S3.2). Definitions only.

`LeanHeapPremise` is ONE existential over a `HeapModel` (design §5, "one bundle"):
* `M` is sound for the layout;
* the allocation entry satisfies `AllocSmall M sz K` and the free entry `FreeSmallCtor M K`
  (`CertiFFI.Card.Rules.Std.Cycle.Call.SatisfiesSafeW`, v2: universal first-return SAFETY only; reviewer-3
  R5 option (iv): the premise states partial correctness through the call, no liveness);
* ENTRY INTEGRITY, inside the same existential (burn-3 R2): at every card entry the Join presents,
  with the object blocks its arguments point to, `Rep` holds and each block is LIVE in the ghost
  heap or is a PERSISTENT object (`PersistentIn`: in the protected image with header `m_rc = 0`;
  Lean places closed constants there, and `lean_dec_ref` never frees an rc-0 object).

Without the last conjunct the bundle is provable with `Rep := False`
(`Proofs.HeapNonVacuity.leanHeapPremise_of_noEntries`); with it, an entry whose argument block
starts in the image with a NONZERO reference count refutes the bundle
(`not_leanHeapPremise_of_entry_in_image`).

Everything is a parameter here. The CLOSED proposition the premises.tsv row names
(`leanHeapPremiseM2`, R-F) instantiates every argument with a concrete Join definition; it is a
separate module, so that this generic form stays model-agnostic (C-generic).
D2621 uses `CalledHeapPremise` for this instantiation. The unrestricted
`LeanHeapPremise` remains available for the original controls.
-/
@[expose] public section
namespace CertiFFI.Card.Runtime
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call
set_option autoImplicit false

/-- Block `b` is a persistent Lean object at view `v`: it lies in the protected image and its
header's `m_rc` (bytes 0-3) reads 0. -/
def PersistentIn (L : Layout) (v : CallViewW) (b : VA × Nat) : Prop :=
  (∀ va, InBlock b va → L.image va) ∧ readLE v.toView b.1 4 = some 0

/-- The Lean heap premise (design §5), generic in the step relation and every launch-record
input. `sz` is the allocation size the card uses (M2: 40); `K` the whole-tree stack bound (M2:
D-ALLOCSTACK's 8192); `Entries s blocks`: `s` is a card entry state of a real execution and
`blocks` the object blocks its arguments point to. -/
def LeanHeapPremise {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallViewW → Nat → Prop)
    (Terminal : St → Prop) (L : Layout) (allocEntry freeEntry : VA) (sz K : Nat)
    (Entries : St → List (VA × Nat) → Prop) : Prop :=
  ∃ M : HeapModel, M.Sound L KW ∧
    SatisfiesSafeW step proj content KW Resv Terminal allocEntry (AllocSmall M sz K) ∧
    SatisfiesSafeW step proj content KW Resv Terminal freeEntry (FreeSmallCtor M K) ∧
    ∀ s blocks, Entries s blocks → ∃ h, M.Rep (proj s) h ∧
      ∀ b ∈ blocks, b ∈ h.live ∨ PersistentIn L (proj s) b

open CertiFFI.Card.Rules.Release.Export.CallRule

/-- D2621. Restrict the two safety obligations to actual calls. The model, its
soundness and integrity at every card entry are unchanged. -/
def CalledHeapPremise {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallViewW → Nat → Prop)
    (Terminal Reached : St → Prop) (L : Layout) (allocEntry freeEntry : VA) (sz K : Nat)
    (Entries : St → List (VA × Nat) → Prop) : Prop :=
  ∃ M : HeapModel, M.Sound L KW ∧
    CalledSafeW step proj content KW Resv Terminal Reached allocEntry (AllocSmall M sz K) ∧
    CalledSafeW step proj content KW Resv Terminal Reached freeEntry (FreeSmallCtor M K) ∧
    ∀ s blocks, Entries s blocks → ∃ h, M.Rep (proj s) h ∧
      ∀ b ∈ blocks, b ∈ h.live ∨ PersistentIn L (proj s) b

theorem LeanHeapPremise.toCalled {St : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal Reached : St → Prop} {L : Layout} {a f : VA} {sz K : Nat}
    {Entries : St → List (VA × Nat) → Prop}
    (h : LeanHeapPremise step proj content KW Resv Terminal L a f sz K Entries) :
    CalledHeapPremise step proj content KW Resv Terminal Reached L a f sz K Entries := by
  obtain ⟨M, hs, ha, hf, he⟩ := h
  exact ⟨M, hs, fun _ u g _ _ _ _ hu _ n t _ => ha u _ g hu n t,
    fun _ u g _ _ _ _ hu _ n t _ => hf u _ g hu n t, he⟩

end CertiFFI.Card.Runtime
end
