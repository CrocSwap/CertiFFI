/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts

/-! Read every result at one live snapshot. A result buffer still uses
its entry address when the callee also returns a flag in that register. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open IsaWitness.Std.Translate IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine OpStep Region
set_option autoImplicit false

def ResultBytes (t : State) (p : VA) {n : Nat} (v : Fin n → BitVec 8) :=
  ∀ j : Fin n, el0ReadByte? (seeReset t) (p + BitVec.ofNat 64 j.val) = some (v j)

theorem readResult {P : VA → Prop} {s t : State} {snap : StateSnap} {p : VA} {n a : Nat}
    (h : Mapped P s) (hs : atSnap s snap t) (fill : Filled P snap.V) (window : SpanAt P p n a) :
    ResultBytes t p (fun j : Fin n => (snap.V (p + BitVec.ofNat 64 j.val)).getD 0) := by
  intro j
  have mem := window.covers j.val j.isLt
  rw [hs.2.2.2.2 _ (h.low _ mem)]
  have present := fill _ mem
  cases eq : snap.V (p + BitVec.ofNat 64 j.val) with
  | none => rw [eq] at present; contradiction
  | some => simp [eq]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
