/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Window
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Std.UserView.Abi
open CertiFFI.Card.OS.Standard.V1Join
theorem segmentAt (n : Nat) (k : LinuxK) {s xs u i a} (p : Steps s xs u)
    (h : i < xs.length) (pre : sufPrev n s (edges n u xs) i = some a) :
    SegEnds n s (edges n u xs) (List.replicate (xs.length+1) k) i k a k a := by
  have l : i < (edges n u xs).length := by rw [count]; exact h
  have hit := List.getElem?_eq_getElem l
  have eq := Option.some.inj (pre.symm.trans (beforeEdge n p hit))
  have env := (cyclesOnly n u xs _ (List.getElem_mem l)).2.1
  have recAt : (List.replicate (xs.length+1) k)[i]? = some k := by
    rw [List.getElem?_replicate,ite_eq_left (by omega)]
  have empty : EnvSeg (edges n u xs) i i := ⟨Nat.le_refl _,fun _ _ lo hi => by omega⟩
  cases i with
  | zero => exact .inl ⟨rfl,recAt,(Option.some.inj pre).symm,0,_,empty,hit,env,recAt,eq⟩
  | succ j =>
    have prevlt : j < (edges n u xs).length := by omega
    have hp := List.getElem?_eq_getElem prevlt
    rw [sufPrev,threadStates,asList,List.getElem?_map,hp] at pre
    exact .inr ⟨j,j+1,_,_,empty,hp,(cyclesOnly n u xs _ (List.getElem_mem prevlt)).2.1,
      hit,env,own n (Nat.le_of_lt h),recAt,(Option.some.inj pre).symm,recAt,eq⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
