/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleFrame

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Machine OSWitness.Contract IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi (read64 readLE addr)
open CertiFFI.Card.OS.Standard (abiView)
set_option autoImplicit false

variable {u : UserSide} {lb : VA} {off : Nat}

/-- The closure check is exact even with links that point back to
earlier records. Use the final pointers of all finite readable chains
as the active set. No stack interval or acyclicity assumption is needed. -/
theorem frameSafe_iff : FrameSafe lb off u ↔ ¬ Sealed lb off u := by
  refine ⟨FrameSafe.excludes,?_⟩
  intro absent
  let active := fun a : VA => ∃ fps : List VA,
    fps.head? = some ((abiView u).gpr 29) ∧
    (∀ i fp fp', fps[i]? = some fp → fps[i + 1]? = some fp' →
      read64 (abiView u) fp = some fp') ∧ fps.getLast? = some a
  refine ⟨active,?_,?_,?_⟩
  · exact ⟨[(abiView u).gpr 29],rfl,(fun i _ _ _ h => by cases h),rfl⟩
  · rintro a b ⟨fps,root,next,last⟩ link
    refine ⟨fps ++ [b],?_,?_,by simp⟩
    · cases fps with
      | nil => cases root
      | cons => exact root
    · intro i p q hp hq
      have lim := (List.getElem?_eq_some_iff.mp hq).choose
      rw [List.length_append,List.length_cons,List.length_nil] at lim
      have lt : i < fps.length := by omega
      rw [List.getElem?_append_left lt] at hp
      by_cases before : i + 1 < fps.length
      · rw [List.getElem?_append_left before] at hq
        exact next _ _ _ hp hq
      · have eq : i + 1 = fps.length := by omega
        rw [eq,List.getElem?_concat_length] at hq
        rw [List.getLast?_eq_getElem?,← eq,Nat.add_sub_cancel] at last
        cases Option.some.inj (last.symm.trans hp)
        cases Option.some.inj hq
        exact link
  · rintro a ⟨fps,root,next,last⟩ lr
    exact absent ⟨fps,root,next,a,last,lr⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
