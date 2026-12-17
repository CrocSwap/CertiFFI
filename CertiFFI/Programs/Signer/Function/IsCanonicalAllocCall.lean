/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.Runtime.Proofs.HeapNonVacuity
public import CertiFFI.Programs.Signer.Interface.Facts
/-!
# `isCanonical` segment 1: the allocation call through `callRule` (lane CC piece 5, non-vacuity)

The first real call site of the M2 card: `bl lean_alloc_small_object_core` at image offset
`allocBlOff` of the pinned signer image (word `allocBlWord`, target `allocTgtOff`; generated
`Facts` names, Doug D2177), with `w0 = 40`
(`isCanonicalSeg1`). This module instantiates the generic `callRule` there, with the heap premise
`LeanHeapPremise` as a NAMED HYPOTHESIS (not an axiom; its premises.tsv row is the closed
`leanHeapPremiseM2`), generic in the step relation like the premise itself:

* `blTarget_isCanonical_alloc`: the `BL` word at `pc` decodes to `pc + allocDisp`, so at
  `base + allocBlOff` the target is `base + allocTgtOff` (the allocator's entry). `allocDisp` and the
  word `allocBlWord` are DERIVED from the generated offsets (A64 `BL imm26`), so a re-pin changes no
  literal here (STEP B, d69f2a75: a backward call).
* `isCanonical_alloc_call`: from the premise, a heap model `M` (sound for the layout) such that at
  that state, given the caller's `BL` facts (`BlEntryW`: callee entry with `x0 = 40`, the
  reservation, `Rep`) and a BL-executing step, a whole macro step EXISTS, and every macro step is
  an ordinary step (one not executing the `BL`, e.g. an interrupt resuming the same state), ends
  terminal, or returns to `base + allocRetOff` with `AllocSmall`'s post, `Preserved`, `tpidr`, the
  content frame, and the facts segment 2 needs (reviewer-2 (e), reviewer-3 R3): the new 40-byte
  block is disjoint from every block live at entry (the `Scalar` argument among them, N5), is
  EL0-writable, and avoids the stack reservation, the protected image and `KW`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call IsaWitness.Release.Export.CallRule
open CertiFFI.Generic.Runtime
set_option autoImplicit false

/-- The `bl lean_alloc_small_object_core` site in `isCanonical`, its return address and the
allocator's entry, base-relative (generated `Facts` names, Doug D2177). -/
def allocBlOff : VA := BitVec.ofNat 64 Facts.decref.isCanon64
def allocRetOff : VA := BitVec.ofNat 64 Facts.scalarIsCanonicalBlLeanAllocSmallObjectCore0RetOff
def allocTgtOff : VA := BitVec.ofNat 64 Facts.allocSmall

/-- The call's displacement, `allocTgtOff - allocBlOff` (mod 2^64; negative when the allocator lies
below the call site). -/
def allocDisp : VA := allocTgtOff - allocBlOff

/-- `bl lean_alloc_small_object_core` at `allocBlOff`: the A64 `BL` encoding (opcode `0b100101` in bits
31-26, `imm26 = allocDisp / 4`) of the generated offsets. The caller ties it to the image: the word is
read at `pc` (`readLE … = some allocBlWord`). -/
def allocBlWord : Nat := (0b100101 <<< 26) + (allocDisp >>> 2).toNat % 2 ^ 26

/-- The displacement is encodable by `BL` (reviewer-2 LOW): 4-aligned and within the signed 28-bit
range `[-2^27, 2^27)`, so `allocBlWord` encodes exactly `allocDisp` (no silent truncation). Decided on
the generated offsets: a re-pin outside the range fails here, not deep in a proof. -/
theorem allocDisp_ok : allocDisp.toNat % 4 = 0 ∧ (allocDisp + BitVec.ofNat 64 (2 ^ 27)).toNat < 2 ^ 28 := by
  decide +kernel

theorem blTarget_isCanonical_alloc (v : CallView) (h : readLE v.toView v.pc 4 = some allocBlWord) :
    blTarget v = some (v.pc + allocDisp) := by
  -- `blTarget`'s body with this module's own match (C-card G2: IsaWitness's `blTarget.match_1`
  -- is never named; `show` is a definitional change)
  show (match readLE v.toView v.pc 4 with
    | some n =>
      let w : BitVec 32 := BitVec.ofNat 32 n
      if w.extractLsb' 26 6 = 0b100101#6 then
        some (v.pc + ((BitVec.append (w.extractLsb' 0 26) (0#2 : BitVec 2)).signExtend 64))
      else none
    | none => none) = _
  rw [h]
  rfl

theorem pc_target (base : VA) : base + allocBlOff + allocDisp = base + allocTgtOff := by
  rw [BitVec.add_assoc]; rfl

theorem pc_ret (base : VA) : base + allocBlOff + 4 = base + allocRetOff := by
  rw [BitVec.add_assoc]; rfl

/-- **callRule at isCanonical's allocation call** (interface v2), from the heap premise as a named
hypothesis. SAFETY only (the premise is safety-only, reviewer-3 R5 (iv)): a macro step from the
`BL` state is an ordinary step (not executing the `BL`: e.g. an interrupt that resumes the same
state; the caller's own step facts cover it), or terminal, or the whole call returning to
`base + allocRetOff` with `AllocSmall`'s `ReturnFactsW` and the freshness facts segment 2 needs. -/
theorem isCanonical_alloc_call {St : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {L : Layout} {base freeEntry : VA} {K : Nat}
    {Entries : St → List (VA × Nat) → Prop}
    (hP : LeanHeapPremise step proj content KW Resv Terminal L (base + allocTgtOff) freeEntry
      40 K Entries) :
    ∃ M : HeapModel, M.Sound L KW ∧
      ∀ (calls : List (VA × Σ σ : Type, CallContractW σ)) (s : St) (h : Heap),
        (proj s).pc = base + allocBlOff →
        readLE (proj s).toView (proj s).pc 4 = some allocBlWord →
        BlEntryW step proj Resv (base + allocTgtOff) (AllocSmall M 40 K) h s →
        ∀ t, StepWithCallsW step proj Terminal calls s t →
          (step s t ∧ ¬ BlStepW proj calls s t) ∨ Terminal t ∨
          ((proj t).pc = base + allocRetOff ∧
            ∃ u, step s u ∧ BlStepW proj calls s u ∧
              ReturnFactsW proj content KW (AllocSmall M 40 K) u h t ∧
              ∀ h', (AllocSmall M 40 K).post (proj u) h (proj t) h' →
                (∀ b ∈ h.live, BlocksDisjoint ((proj t).gpr 0, 40) b) ∧
                (∀ va, InBlock ((proj t).gpr 0, 40) va → (proj t).writable va = true) ∧
                ∀ va, InBlock ((proj t).gpr 0, 40) va →
                  ¬ L.stackResv va ∧ ¬ L.image va ∧ ¬ L.envPages va ∧ ¬ KW va) := by
  obtain ⟨M, hS, hA, _, _⟩ := hP
  refine ⟨M, hS, fun calls s h hpc hword hent t ht => ?_⟩
  have htgt : blTarget (proj s).toCallView = some (base + allocTgtOff) := by
    rw [blTarget_isCanonical_alloc _ hword]
    show some ((proj s).pc + allocDisp) = _
    rw [hpc, pc_target]
  rcases callRule (calls := calls) hA htgt hent t ht with hord | hT | ⟨hret, u, hsu, hbl, hRF⟩
  · exact Or.inl hord
  · exact Or.inr (Or.inl hT)
  · refine Or.inr (Or.inr ⟨by rw [hret, hpc, pc_ret], u, hsu, hbl, hRF, fun h' hpost => ?_⟩)
    have hrep : M.Rep (proj u) h := (callEntryW_pre (hent u hsu (blStep_pc htgt hbl)).1).2.2.2.2
    exact ⟨allocSmall_fresh hS hrep hpost, fun va hin => (hpost.2.1 va hin).2.2.1,
      allocSmall_avoids hS hpost⟩

end CertiFFI.Programs.Signer.Function.IsCanonicalAllocCall
end
