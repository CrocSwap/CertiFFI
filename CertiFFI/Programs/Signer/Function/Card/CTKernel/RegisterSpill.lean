/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SavedPair

/-! A saved register or register pair in the current byte view. -/
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.CTKernel.EC
open OSWitness.Machine
set_option autoImplicit false

def Spill (V : CertiFFI.Card.Walk.Bytes) (q : VA) (n : Nat) (d : BitVec (n*8)) :=
  ∀ j < n, V (q + BitVec.ofNat 64 j) = some (d.extractLsb' (8*j) 8)

variable {V W : CertiFFI.Card.Walk.Bytes} {q p : VA}
  {P : VA → Prop} {a b n m : Nat} {s : State} {d : BitVec (n*8)}

theorem Spill.store (small : n < 2^64) :
    Spill (patch V q n (fun j => d.extractLsb' (8*j) 8)) q n d :=
  fun _ hj => patch_inside hj small

theorem Spill.keep (h : Spill V q n d) {f : Nat → BitVec 8}
    (here : SpanAt P q n a) (other : SpanAt P p m b) (sep : Apart p m q n) :
    Spill (patch V p m f) q n d := by
  intro j hj
  rw [patch_outside, h j hj]
  rintro ⟨i,hi,eq⟩
  apply sep.excludes other here j hj
  exact ⟨i,hi,by rw [eq]; rfl⟩

theorem Spill.read (h : Spill V q n d) (mem : Mapped P s)
    (here : SpanAt P q n a) : ReadOK s V q n d :=
  ⟨h,fun j hj => mem.normal _ (here.covers j hj),here.low⟩

theorem Apart.slices {l r : Nat} (frame : SpanAt P p n a) (x y : Nat)
    (fit : x+l ≤ n ∧ y+r ≤ n) (sep : x+l ≤ y ∨ y+r ≤ x) :
    Apart (p + BitVec.ofNat 64 x) l (p + BitVec.ofNat 64 y) r := by
  have := frame.low
  unfold Apart
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem Spill.carry {u t : State} {snap : StateSnap}
    {dst stack : VA} {depth width : Nat}
    (h : Spill snap.V q n d) (atU : atSnap s snap u)
    (mem : Mapped P t) (here : SpanAt P q n a)
    (output : SpanAt P dst width b) (budget : SpanAt P stack depth 16)
    (out : Apart dst width q n) (stk : Apart stack depth q n)
    (frame : ∀ x, Untagged x → ¬ InFoot dst width x → ¬ InFoot stack depth x →
      el0ReadByte? t x = el0ReadByte? u x) :
    Spill (el0ReadByte? (seeReset t)) q n d := by
  intro j hj
  have low := mem.low _ (here.covers j hj)
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,frame _ low
    (out.excludes output here j hj) (stk.excludes budget here j hj),
    ← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,atU.2.2.2.2 _ low,h j hj]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
