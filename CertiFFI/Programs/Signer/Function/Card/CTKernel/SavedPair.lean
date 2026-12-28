/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.RecordedReturn
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

/-! Track the contents of a live saved pair through intervening stores
and transitions. This does not assert that the slot is private. -/
open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open CertiFFI.Programs.Signer.Function.CTKernel.EC
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
set_option autoImplicit false

def SavedPair (V : CertiFFI.Card.Walk.Bytes) (q lo hi : VA) :=
  ∀ j < 16, V (q + BitVec.ofNat 64 j) = some ((pair16 lo hi).extractLsb' (8*j) 8)

variable {V W : CertiFFI.Card.Walk.Bytes} {q p lo hi : VA}
  {P : VA → Prop} {a b n : Nat} {s : State}

theorem SavedPair.store :
    SavedPair (patch V q 16 (fun j => (pair16 lo hi).extractLsb' (8*j) 8)) q lo hi :=
  fun _ hj => patch_inside hj (by decide)

theorem SavedPair.transport (h : SavedPair V q lo hi)
    (same : ∀ j < 16, W (q + BitVec.ofNat 64 j) = V (q + BitVec.ofNat 64 j)) :
    SavedPair W q lo hi :=
  fun j hj => (same j hj).trans (h j hj)

theorem SavedPair.keep (h : SavedPair V q lo hi) {f : Nat → BitVec 8}
    (here : SpanAt P q 16 a) (other : SpanAt P p n b) (sep : Apart p n q 16) :
    SavedPair (patch V p n f) q lo hi := by
  apply h.transport
  intro j hj
  apply patch_outside
  rintro ⟨i,hi,eq⟩
  apply sep.excludes other here j hj
  exact ⟨i,hi,by rw [eq]; rfl⟩

theorem SavedPair.read (h : SavedPair V q lo hi) (mem : Mapped P s)
    (here : SpanAt P q 16 a) : ReadOK s V q 16 (pair16 lo hi) :=
  ⟨h,fun j hj => mem.normal _ (here.covers j hj),here.low⟩

theorem Apart.slots (frame : SpanAt P p n a) (x y : Nat)
    (fit : x+16 ≤ n ∧ y+16 ≤ n) (sep : x+16 ≤ y ∨ y+16 ≤ x) :
    Apart (p + BitVec.ofNat 64 x) 16 (p + BitVec.ofNat 64 y) 16 := by
  have := frame.low
  unfold Apart
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Apart.windows {m : Nat} (h : Apart p n q m) (l : SpanAt P p n a) (r : SpanAt P q m b)
    (x y : Nat) (fit : x+16 ≤ n ∧ y+16 ≤ m) :
    Apart (p + BitVec.ofNat 64 x) 16 (q + BitVec.ofNat 64 y) 16 := by
  have := l.low
  have := r.low
  unfold Apart at *
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem SavedPair.resume {E : Region.Env} {u t : State} {snap : StateSnap}
    {dst stack : VA} {depth : Nat}
    (h : SavedPair snap.V q lo hi) (atU : atSnap s snap u)
    (child : Returns E P dst stack depth u t) (here : SpanAt P q 16 a)
    (output : SpanAt P dst 32 b) (budget : SpanAt P stack depth 16)
    (out : Apart dst 32 q 16) (stk : Apart stack depth q 16) :
    SavedPair (el0ReadByte? (seeReset t)) q lo hi := by
  apply h.transport
  intro j hj
  have low := child.mem.low _ (here.covers j hj)
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,child.frame _ low
    (out.excludes output here j hj) (stk.excludes budget here j hj),
    ← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,atU.2.2.2.2 _ low]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
