/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Card
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Actual
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 missingSysValid)
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
open IsaWitness.Std.UserView.Abi OSWitness.Standard.V1Join
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Std.UserView IsaWitness.Std.Cycle

open CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
attribute [local instance] missingSysValid

/-- Apply the conditional model card to the actual deployment run. The real
path, model path and indexed view all retain the same raw cycle positions.
The universal invariant is an open proof obligation. -/
theorem executionCard {g : Setup} {a : Input} {r : LaunchRecord}
    {D : DeploymentConstraints r.os} {img : Image} {M : RealSys}
    (A : Adequate r.vvar r.vdso r.fa Rat D r.tidOf r.main M)
    (runs : ExecutesPaths r.vvar r.vdso r.fa D r.main M (X g a r))
    (invariant : PathInvariant g a r D img) {x : RealRun} (hx : D.Executes x) :
    ∃ k s seq ks ls kf sf v, X g a r k s ∧ RealPath M k s seq ks ls kf sf ∧
      x = runOf r.vvar r.vdso r.fa r.main s seq kf ∧
      Path r.vvar r.vdso r.fa Rat D r.tidOf r.main k s seq ks (ls.map Prod.fst) kf sf ∧
      IndexedView r.os Rat D (r.tidOf r.main) r.main s k seq ks v kf sf ∧
      CardLtbV1Body I0 hI0 Words.invNoLs64 r.vvar r.vdso r.fa D r.tidOf r.main
        (SignerFootprint r) (addr r Facts.lessThanBitOff) r.base img Facts.sealOff flow
        (CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0)
        (fun u => CertiFFI.Card.CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView u).sp 0)
        x k (threadStates seq r.main) v := by
  obtain ⟨k,s,seq,ks,ls,kf,sf,init,p,rfl⟩ := (runs x).mp hx
  have path := asModel (r := r) A p
  obtain ⟨v,view,card⟩ := pathCard invariant init path
  exact ⟨k,s,seq,ks,ls,kf,sf,v,init,p,rfl,path,view,card⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
