/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSeal

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Machine OSWitness.Contract IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi (read64 readLE addr)
open CertiFFI.Card.OS.Standard (abiView)
set_option autoImplicit false

variable {u : UserSide} {lb : VA} {off : Nat}

/-- A set of possible frame addresses. Follow all readable links, even
in cyclic chains. Unreachable stack words are unconstrained. -/
def FrameSafe (lb : VA) (off : Nat) (u : UserSide) : Prop :=
  ∃ active : VA → Prop,
    active ((abiView u).gpr 29) ∧
    (∀ a b, active a → read64 (abiView u) a = some b → active b) ∧
    ∀ a, active a → read64 (abiView u) (addr a 8) ≠ some (addr lb off)

theorem FrameSafe.excludes (h : FrameSafe lb off u) : ¬ Sealed lb off u := by
  obtain ⟨active,root,step,avoid⟩ := h
  rintro ⟨fps,head,next,fp,last,lr⟩
  have all : ∀ (i : Nat) (a : VA), fps[i]? = some a → active a := by
    intro i
    induction i with
    | zero =>
      intro a ha
      rw [List.head?_eq_getElem?] at head
      exact Option.some.inj (head.symm.trans ha) ▸ root
    | succ i ih =>
      intro a ha
      have lt : i < fps.length := Nat.lt_trans (Nat.lt_succ_self _)
        (List.getElem?_eq_some_iff.mp ha).choose
      have hi := List.getElem?_eq_getElem lt
      exact step _ _ (ih _ hi) (next i _ _ hi ha)
  rw [List.getLast?_eq_getElem?] at last
  exact avoid fp (all _ _ last) lr

theorem FrameSafe.unreadable
    (h : (abiView u).mem ((abiView u).gpr 29) = none)
    (k : (abiView u).mem (addr ((abiView u).gpr 29) 8) = none) :
    FrameSafe lb off u := by
  refine ⟨fun a => a = (abiView u).gpr 29,rfl,?_,?_⟩
  · rintro _ b rfl hb
    simp only [read64,readLE,h] at hb
    cases hb
  · rintro _ rfl ha
    simp only [read64,readLE,k] at ha
    cases ha

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
