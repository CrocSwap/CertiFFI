/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Runtime.Defs.Premise
/-!
# Heap premise: non-vacuity and the freshness facts a card uses (S3.1-S3.2 checks)

* `leanHeapPremise_of_noEntries`: with no card entry, the bundle holds with `Rep := False` (when
  `own ⊆ step`). So the entry-integrity conjunct is what makes the premise say something (R2).
* `not_leanHeapPremise_of_entry_in_image`: an entry whose argument block starts in the image refutes
  the bundle. So the premise is not a tautology either.
* `allocSmall_fresh`: under `Sound` and `Rep v h`, the block `AllocSmall` returns is disjoint from
  every block live at entry (reviewer-2 (e), N5 for the argument block).
* `allocSmall_avoids`: the new block avoids the stack reservation, the image, [vdso]/[vvar] and KW
  (so segment 2's stores clobber neither the caller's frame nor `.rodata`/`.data`).
-/
@[expose] public section
namespace CertiFFI.Generic.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
set_option autoImplicit false

/-- The empty heap model: no valid heap, no region, nothing private. -/
private def emptyModel : HeapModel where
  Rep _ _ := False
  region _ _ := False
  private_ _ _ := False

private theorem emptyModel_sound (L : Layout) (KW : VA → Prop) : emptyModel.Sound L KW :=
  ⟨fun _ _ h => h.elim (fun h => h.elim) (fun h => h.elim), fun _ _ h => h.elim,
    fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩

/-- Without card entries the bundle is provable with `Rep := False`: the entry conjunct is what
excludes that model (burn-3 R2). -/
theorem leanHeapPremise_of_noEntries {St : Type} (step own : St → St → Prop)
    (proj : St → CallViewW) (content : St → VA → Option (BitVec 8)) (KW : VA → Prop)
    (Resv : CallViewW → Nat → Prop) (Terminal : St → Prop) (L : Layout) (allocEntry freeEntry : VA)
    (sz K : Nat) (Entries : St → List (VA × Nat) → Prop)
    (hown : ∀ u u', own u u' → step u u') (hnone : ∀ s b, ¬ Entries s b) :
    LeanHeapPremise step own proj content KW Resv Terminal L allocEntry freeEntry sz K Entries := by
  refine ⟨emptyModel, emptyModel_sound L KW, ⟨?_, hown, fun _ => 0, ?_⟩, ⟨?_, hown, fun _ => 0, ?_⟩,
    fun s b h => (hnone s b h).elim⟩
  · intro _ _ _ hE; exact hE.2.2.2.2.2.2.2.2.elim
  · intro _ _ _ _ hE; exact hE.2.2.2.2.2.2.2.2.elim
  · intro _ _ _ hE; exact hE.2.2.2.2.2.2.elim
  · intro _ _ _ _ hE; exact hE.2.2.2.2.2.2.elim

/-- An entry whose argument block (of positive size) starts in the image refutes the bundle. -/
theorem not_leanHeapPremise_of_entry_in_image {St : Type} (step own : St → St → Prop)
    (proj : St → CallViewW) (content : St → VA → Option (BitVec 8)) (KW : VA → Prop)
    (Resv : CallViewW → Nat → Prop) (Terminal : St → Prop) (L : Layout) (allocEntry freeEntry : VA)
    (sz K : Nat) (Entries : St → List (VA × Nat) → Prop) (s : St) (p : VA) (n : Nat)
    (hn : 0 < n) (hent : Entries s [(p, n)]) (himg : L.image p) :
    ¬ LeanHeapPremise step own proj content KW Resv Terminal L allocEntry freeEntry sz K
      Entries := by
  rintro ⟨M, hS, _, _, hEnt⟩
  obtain ⟨h, hrep, hmem⟩ := hEnt s _ hent
  have hin : InBlock (p, n) p := ⟨0, hn, by simp [addr]⟩
  have hr := hS.2.1 _ h hrep (p, n) (hmem _ (List.mem_singleton_self _)) p hin
  exact (hS.1 _ _ (Or.inl hr.1)).2.1 himg

/-- Freshness (reviewer-2 (e)): the block `AllocSmall` returns shares no byte with a block live at
entry. -/
theorem allocSmall_fresh {M : HeapModel} {L : Layout} {KW : VA → Prop} {sz K : Nat}
    {v v' : CallViewW} {h h' : Heap} (hS : M.Sound L KW) (hrep : M.Rep v h)
    (hpost : (AllocSmall M sz K).post v h v' h') :
    ∀ b ∈ h.live, BlocksDisjoint (v'.gpr 0, sz) b :=
  fun b hb va hin hinb => (hS.2.1 v h hrep b hb va hinb).2 (hpost.2.1 va hin).1

/-- The block `AllocSmall` returns avoids the stack reservation, the image, the environment pages
and `KW`. -/
theorem allocSmall_avoids {M : HeapModel} {L : Layout} {KW : VA → Prop} {sz K : Nat}
    {v v' : CallViewW} {h h' : Heap} (hS : M.Sound L KW)
    (hpost : (AllocSmall M sz K).post v h v' h') (va : VA) (hin : InBlock (v'.gpr 0, sz) va) :
    ¬ L.stackResv va ∧ ¬ L.image va ∧ ¬ L.envPages va ∧ ¬ KW va :=
  hS.1 v' va (Or.inl (hpost.2.1 va hin).2.2.2.1)

end CertiFFI.Generic.Runtime
end
