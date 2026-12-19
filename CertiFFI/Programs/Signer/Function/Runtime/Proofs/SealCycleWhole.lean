/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCut
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleLaunch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleJunction
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleConditions
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner

public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.OS.MemLink
open CertiFFI.Abi (imageStored)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux (LinuxK)
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel (ChipMemConfig)
open IsaWitness.Std.UserView.Abi (View read64)
set_option autoImplicit false

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : CycleProj} {C : ChipMemConfig}
  {k0 kf : LinuxK} {s : State} {x : RealRun} {seq : List RunStep} {ks : List LinuxK}
  {img : CertiFFI.Card.Rules.Std.UserView.Abi.Image}

/-- Use exactly the history checked for the frame guard. Preserve its
launch record and all own posts, including the final environment chain.
The missing deployment-specific image and frame checks are explicit. -/
theorem whole
    (c2 : C2At r.os D C P) (isa : HwISAC r.os Rat D P) (range : CovRange r.os D P)
    (hx : D.Executes x) (launch : LaunchK r.os r.tidOf r.main x k0)
    (run : SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k0 seq ks)
    (states : (threadStates seq r.main).map userSide = (x.states r.main).map userSide)
    (last : ks.getLast? = some kf) (out : r.os.Output kf = x.output)
    (start : x.start r.main = some s)
    (entry : s.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff)
    (image : ∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.2.1 →
      let va := r.base + BitVec.ofNat 64 (seg.1 + j)
      let mem := (userSide {s with mem := x.init}).mem va
      ∃ b, imageStored hexByteAt r.base SignerImage.segments va = some b ∧
        (mem = some b ∨ (mem = none ∧ k0.stored va = some b)))
    (initial : FrameSafe r.base Facts.sealOff (userSide {s with mem := x.init}))
    (posts : ∀ (i : Nat) (u : RunStep), seq[i]? = some u → u.n = r.main → u.env = false →
      FrameSafe r.base Facts.sealOff (userSide u.post)) :
    (∀ i t, prevState x r.main (x.states r.main) i = some t →
      ¬ Sealed r.base Facts.sealOff (userSide t)) ∧
    ∃ vs, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
      r.os Rat D r.tidOf r.main x k0 (threadStates seq r.main) vs ∧
      LaunchPin r.vvar r.vdso r.fa r.main (r.base + BitVec.ofNat 64 SignerImage.entryOff)
        (ImageAtLaunch r) x k0 (threadStates seq r.main) vs := by
  obtain ⟨vs,view,_⟩ := History.wholeView launch run
    (fun _ _ recAt => recordedSail c2 isa range hx recAt) states last out
  refine ⟨(guard_iff x states).mpr ⟨?_,posts⟩,vs,view,(signerPin launch start entry image _ vs).2⟩
  intro t ht
  cases Option.some.inj (start.symm.trans ht)
  exact initial

end CertiFFI.Programs.Signer.Runtime.SealCycle
end
