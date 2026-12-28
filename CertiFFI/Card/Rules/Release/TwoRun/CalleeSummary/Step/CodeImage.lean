/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.SeeResetViewFacts
/-!
# `Release.TwoRun.CalleeSummary.Step.CodeImage`: the callee's code across its trace (D2309)

`CodeImg u base len img`: for each `i < len`, the low EL0 byte at `base + i` reads `img i`, the
EL0 fetch of `base + i` succeeds, and the fetch walk's descriptor bytes there are backed RAM
(`FetchBacked`, `LineCert.nextWordFacts_at`'s `hdesc`). `CodeImg.keep`: two memory hops (any
in-scope user cycle, `cycle_hops`) with the code bytes kept (`Bytes.bytes_of_reach` /
`bytes_of_store`) keep the image. `CodeImg.codeAt` / `CodeImg.backed` project the `CodeAtPC` and
`hdesc` premises at a code address.
-/
open IsaWitness.Release.Export.CodeFetchView (FetchBacked)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

theorem FetchBacked.hop {s e : State} (h : Hop s e) {x : BitVec 64} (hb : FetchBacked s x) :
    FetchBacked e x := fun c hc =>
  Hop.fetchReads h ((h.2 x).symm.trans hc) (hb c ((h.2 x).symm.trans hc))

/-- **Two hops with the code bytes kept keep the image.** -/
theorem CodeImg.keep {s x t : State} (h1 : Hop s x) (h2 : Hop x t) {base : BitVec 64}
    {len : Nat} {img : Nat → BitVec 8}
    (hb : ∀ i < len, el0ReadByte? t (base + BitVec.ofNat 64 i) =
      el0ReadByte? s (base + BitVec.ofNat 64 i))
    (h : CodeImg s base len img) : CodeImg t base len img := fun i hi =>
  ⟨(hb i hi).trans (h i hi).1, Hop.fetchable h2 (Hop.fetchable h1 (h i hi).2.1),
    _root_.CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchBacked.hop h2 (_root_.CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchBacked.hop h1 (h i hi).2.2)⟩
end

theorem addr_succ (base : BitVec 64) (k j : Nat) :
    base + BitVec.ofNat 64 (k + j) = base + BitVec.ofNat 64 k + BitVec.ofNat 64 j := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

/-- The four code bytes at `base + k` give `CodeAtPC`. -/
theorem CodeImg.codeAt {u : State} {base : BitVec 64} {len : Nat} {img : Nat → BitVec 8}
    (h : CodeImg u base len img) {k : Nat} (hk : k + 3 < len) :
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC u (base + BitVec.ofNat 64 k) (img k) (img (k + 1)) (img (k + 2)) (img (k + 3)) := by
  have a := fun j (hj : k + j < len) => by
    have e := h (k + j) hj
    rw [addr_succ] at e
    exact e
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have a2 := a 2 (by omega)
  have a3 := a 3 hk
  simp only [Nat.add_zero, BitVec.add_zero] at a0
  exact ⟨a0.1, a1.1, a2.1, a3.1, a0.2.1, a1.2.1, a2.2.1, a3.2.1⟩

/-- The fetch-walk backing at `base + k`. -/
theorem CodeImg.backed {u : State} {base : BitVec 64} {len : Nat} {img : Nat → BitVec 8}
    (h : CodeImg u base len img) {k : Nat} (hk : k < len) :
    FetchBacked u (base + BitVec.ofNat 64 k) :=
  (h k hk).2.2

section
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem CodeImg.seeReset {u : State} {base : BitVec 64} {len : Nat} {img : Nat → BitVec 8} :
    CodeImg (IsaWitness.Std.Cycle.seeReset u) base len img ↔
      CodeImg u base len img := by
  unfold CodeImg FetchBacked
  simp only [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset, IsaWitness.Release.Export.SeeResetView.el0FetchPA?_seeReset,
    IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl
end

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
