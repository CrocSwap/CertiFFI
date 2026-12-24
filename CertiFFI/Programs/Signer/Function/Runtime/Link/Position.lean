/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Active
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Std.UserView.Abi
open CertiFFI.Card.OS.Standard.V1Join
open LinkConsumers

theorem splitView (n : Nat) {s xs e t ys z}
    (preSteps : Steps s xs e) (run : Steps e (e :: ys) z)
    (next : Steps t ys z) :
    let seq := edges n z (xs ++ e :: ys)
    sufPrev n s seq xs.length = some e ∧
      (threadStates seq n)[xs.length]? = some t ∧
      sufPrev n s seq (xs ++ e :: ys).length = some z ∧
      (threadStates seq n).length = (xs ++ e :: ys).length := by
  have p := preSteps.append run
  dsimp only
  refine ⟨(atView n p).mpr ?_,?_,(atView n p).mpr ?_,?_⟩
  · rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.sub_self]; rfl
  · change (s :: threadStates (edges n z (xs ++ e :: ys)) n)[xs.length+1]? = some t
    rw [states n p,List.append_assoc,List.getElem?_append_right (by omega),
      show xs.length+1-xs.length = 1 by omega]
    cases next <;> rfl
  · rw [List.getElem?_append_right (by omega),Nat.sub_self]; rfl
  · rw [threadStates,asList,List.length_map,count]

theorem firstWindow (n : Nat) {s xs e ys z ret}
    (preSteps : Steps s xs e) (run : Steps e ys z)
    (first : ∀ a ∈ ys, ¬ CardReturned ret a) :
    InWindowS n s (edges n z (xs ++ ys)) xs.length ret (xs ++ ys).length := by
  refine ⟨by simp,?_⟩
  intro j a lo hi ha
  have h := (atView n (preSteps.append run)).mp ha
  rw [List.getElem?_append_left hi,List.getElem?_append_right lo] at h
  exact first a (List.mem_of_getElem? h)

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
