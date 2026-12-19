/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.Premise
/-!
# Heap premise: non-vacuity and the freshness facts a card uses (S3.1-S3.2 checks)

* `leanHeapPremise_of_noEntries`: with no card entry, the bundle holds with `Rep := False` (when
  any step relation). So the entry-integrity conjunct is what makes the premise say something (R2).
* `not_leanHeapPremise_of_entry_in_image`: an entry whose argument block starts in the image with a
  nonzero reference count refutes the bundle. So the premise is not a tautology either.
* `leanHeapPremise_with_entry` (burn-3): the bundle, entry integrity included, holds with a
  NONTRIVIAL heap model (`Rep h := h = [(p, n)]`) at a nonempty entry set, for any layout that the
  block `(p, n)` avoids. The contract halves hold there because no state meets the reservation
  (`Resv := ⊥`): this witnesses that `Sound` and entry integrity are jointly satisfiable with a live
  argument block, not that the allocator's contracts are (that is the premise's evidence).
* `callEntryW_resv`, `callEntryW_pre`: named projections of `CallEntryW` (C-card G2: no
  IsaWitness auxiliary is cited).
* `allocSmall_fresh`: under `Sound` and `Rep v h`, the block `AllocSmall` returns is disjoint from
  every block live at entry (reviewer-2 (e), N5 for the argument block).
* `allocSmall_avoids`: the new block avoids the stack reservation, the image, [vdso]/[vvar] and KW
  (so segment 2's stores clobber neither the caller's frame nor `.rodata`/`.data`).
-/
@[expose] public section
namespace CertiFFI.Card.Runtime
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call
set_option autoImplicit false

/-- `CallEntryW`'s body restated here (C-card G2): elaborating `gpr 30` in this module makes
its own `NeZero` instance, so a client that projects a `CallEntryW` hypothesis through these
lemmas never cites IsaWitness's auxiliary `CallEntryW._proof_1`; the kernel accepts the
restatement by unfolding and proof irrelevance. -/
theorem callEntryW_unfold {St σ : Type} {proj : St → CallViewW} {Resv : CallViewW → Nat → Prop}
    {entry : VA} {C : CallContractW σ} {s : St} {ret : VA} {g : σ}
    (h : CallEntryW proj Resv entry C s ret g) :
    (proj s).pc = entry ∧ (proj s).gpr 30 = ret ∧ CertiFFI.Card.Rules.Std.UserView.Abi.SpAligned (proj s).toView ∧
      Resv (proj s) C.stack ∧ C.pre (proj s) g := h

/-- The reservation conjunct of a `CallEntryW`. -/
theorem callEntryW_resv {St σ : Type} {proj : St → CallViewW} {Resv : CallViewW → Nat → Prop}
    {entry : VA} {C : CallContractW σ} {s : St} {ret : VA} {g : σ}
    (h : CallEntryW proj Resv entry C s ret g) : Resv (proj s) C.stack :=
  (callEntryW_unfold h).2.2.2.1

/-- The precondition conjunct of a `CallEntryW`. -/
theorem callEntryW_pre {St σ : Type} {proj : St → CallViewW} {Resv : CallViewW → Nat → Prop}
    {entry : VA} {C : CallContractW σ} {s : St} {ret : VA} {g : σ}
    (h : CallEntryW proj Resv entry C s ret g) : C.pre (proj s) g :=
  (callEntryW_unfold h).2.2.2.2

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
theorem leanHeapPremise_of_noEntries {St : Type} (step : St → St → Prop)
    (proj : St → CallViewW) (content : St → VA → Option (BitVec 8)) (KW : VA → Prop)
    (Resv : CallViewW → Nat → Prop) (Terminal : St → Prop) (L : Layout) (allocEntry freeEntry : VA)
    (sz K : Nat) (Entries : St → List (VA × Nat) → Prop)
    (hnone : ∀ s b, ¬ Entries s b) :
    LeanHeapPremise step proj content KW Resv Terminal L allocEntry freeEntry sz K Entries := by
  refine ⟨emptyModel, emptyModel_sound L KW, ?_, ?_, fun s b h => (hnone s b h).elim⟩
  · intro _ _ _ hE; exact (callEntryW_pre hE).2.2.2.2.elim
  · intro _ _ _ hE; exact (callEntryW_pre hE).2.2.elim

/-- An entry whose argument block (of positive size) starts in the image, with a header `m_rc`
that does not read 0, refutes the bundle. -/
theorem not_leanHeapPremise_of_entry_in_image {St : Type} (step : St → St → Prop)
    (proj : St → CallViewW) (content : St → VA → Option (BitVec 8)) (KW : VA → Prop)
    (Resv : CallViewW → Nat → Prop) (Terminal : St → Prop) (L : Layout) (allocEntry freeEntry : VA)
    (sz K : Nat) (Entries : St → List (VA × Nat) → Prop) (s : St) (p : VA) (n : Nat)
    (hn : 0 < n) (hent : Entries s [(p, n)]) (himg : L.image p)
    (hrc : readLE (proj s).toView p 4 ≠ some 0) :
    ¬ LeanHeapPremise step proj content KW Resv Terminal L allocEntry freeEntry sz K
      Entries := by
  rintro ⟨M, hS, _, _, hEnt⟩
  obtain ⟨h, hrep, hmem⟩ := hEnt s _ hent
  have hin : InBlock (p, n) p := ⟨0, hn, by simp [addr]⟩
  rcases hmem _ (List.mem_singleton_self _) with hl | hpers
  · have hr := hS.2.1 _ h hrep (p, n) hl p hin
    exact (hS.1 _ _ (Or.inl hr.1)).2.1 himg
  · exact hrc hpers.2

/-- The one-block heap model: the only valid heap holds exactly `(p, n)`, the region is that
block, nothing is private. -/
private def oneBlockModel (p : VA) (n : Nat) : HeapModel where
  Rep _ h := h = ⟨[(p, n)]⟩
  region _ va := InBlock (p, n) va
  private_ _ _ := False

/-- **Satisfiable with a live argument block** (burn-3 D-LEANHEAP): with entries `s0 ↦ [(p, n)]`,
the bundle holds with `Rep ≠ False`. -/
theorem leanHeapPremise_with_entry {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Terminal : St → Prop) (L : Layout)
    (allocEntry freeEntry : VA) (sz K : Nat) (s0 : St) (p : VA) (n : Nat)
    (hL : ∀ va, InBlock (p, n) va → ¬ L.stackResv va ∧ ¬ L.image va ∧ ¬ L.envPages va ∧ ¬ KW va) :
    LeanHeapPremise step proj content KW (fun _ _ => False) Terminal L allocEntry freeEntry sz K
      (fun s b => s = s0 ∧ b = [(p, n)]) := by
  refine ⟨oneBlockModel p n, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ va h
    rcases h with h | h
    · exact hL va h
    · exact h.elim
  · intro _ h hr b hb va hin
    have hb' : b = (p, n) := by
      have : h = ⟨[(p, n)]⟩ := hr
      subst this
      simpa using hb
    subst hb'
    exact ⟨hin, id⟩
  · intro _ h hr
    have : h = ⟨[(p, n)]⟩ := hr
    subst this
    exact List.pairwise_singleton _ _
  · intro _ _ _ hr _ _
    exact hr
  · intro _ _ _ hE; exact (callEntryW_resv hE).elim
  · intro _ _ _ hE; exact (callEntryW_resv hE).elim
  · rintro s b ⟨_, rfl⟩
    exact ⟨⟨[(p, n)]⟩, rfl, fun b hb => Or.inl hb⟩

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
