/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KeepsDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
/-!
# `Release.TwoRun.CalleeSummary.Step.Keeps`: what a chain of hops keeps (D2309 C1)

`Keeps u v`: the configuration, EL0 fetchability and `FetchBacked` of every VA carry from `u` to
`v`. Every `Hop` keeps them (`Keeps.of_hop`), and they compose (`Keeps.trans`), so a callee's
trace carries them from its entry to its return. With the bytes kept, a code image carries too
(`CodeImg.keepK`): the caller's return word, `CodeImg` of four bytes from `CodeAtPC`
(`codeImg4`).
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

theorem Keeps.refl (u : State) : Keeps u u := ⟨fun _ => rfl, fun _ h => h, fun _ h => h⟩

theorem Keeps.trans {u v w : State} (h1 : Keeps u v) (h2 : Keeps v w) : Keeps u w :=
  ⟨fun q => (h2.1 q).trans (h1.1 q), fun x h => h2.2.1 x (h1.2.1 x h),
    fun x h => h2.2.2 x (h1.2.2 x h)⟩

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

theorem Keeps.of_hop {u v : State} (h : Hop u v) : Keeps u v :=
  ⟨h.2, fun _ hx => Hop.fetchable h hx, fun _ hb => _root_.CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchBacked.hop h hb⟩

end

/-- **A code image carries along `Keeps` with its bytes kept.** -/
theorem CodeImg.keepK {u v : State} (h : Keeps u v) {base : BitVec 64} {len : Nat}
    {img : Nat → BitVec 8}
    (hb : ∀ i < len, el0ReadByte? v (base + BitVec.ofNat 64 i) =
      el0ReadByte? u (base + BitVec.ofNat 64 i))
    (hc : CodeImg u base len img) : CodeImg v base len img := fun i hi =>
  ⟨(hb i hi).trans (hc i hi).1, h.2.1 _ (hc i hi).2.1, h.2.2 _ (hc i hi).2.2⟩

/-- **`CodeAtPC` with backed fetch walks is a four-byte image.** -/
theorem codeImg4 {u : State} {pc : BitVec 64} {e0 e1 e2 e3 : BitVec 8}
    (h : IsaWitness.Release.Export.CodeFetchView.CodeAtPC u pc e0 e1 e2 e3) (hb : ∀ j < 4, FetchBacked u (pc + BitVec.ofNat 64 j)) :
    CodeImg u pc 4 (img4 e0 e1 e2 e3) := by
  obtain ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩ := h
  intro i hi
  match i, hi with
  | 0, _ =>
    have e : pc + BitVec.ofNat 64 0 = pc := by simp
    exact ⟨by rw [e]; exact r0, by rw [e]; exact f0, hb 0 (by decide)⟩
  | 1, _ => exact ⟨r1, f1, hb 1 (by decide)⟩
  | 2, _ => exact ⟨r2, f2, hb 2 (by decide)⟩
  | 3, _ => exact ⟨r3, f3, hb 3 (by decide)⟩
  | k + 4, h => omega

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
