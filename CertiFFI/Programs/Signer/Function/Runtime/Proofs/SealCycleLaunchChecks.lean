/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleLaunch
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Abi (imageStored Seg)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Linux (LinuxK)
open IsaWitness.Std (State)
set_option autoImplicit false

variable {r : LaunchRecord} {k : LinuxK} {s : State} {x : RealRun}

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Programs.Signer.Function.Card.T3N

/-- The actual ELF launch model with a resident entry page and backing
for the remaining segments exercises the independent PC and pin together.
This checks the optional-byte specification, not file totality. -/
example (record : LaunchRecord) (ys : List State) (ks : List LinuxK) :
    let a := {record with base := entry - BitVec.ofNat 64 Facts.entryOff}
    let l := k0 (imageStored hexByteAt a.base SignerImage.segments) (a.tidOf a.main)
    let z := T3.runN a.main launch ys ([],[])
    LaunchK a.os a.tidOf a.main z l ∧
    launch.regs._PC = a.base + BitVec.ofNat 64 SignerImage.entryOff ∧
    LaunchPin a.vvar a.vdso a.fa a.main (a.base + BitVec.ofNat 64 SignerImage.entryOff)
      (ImageAtLaunch a) z l ys ks := by
  intro a l z
  have start : z.start a.main = some launch := by simp [z,T3.runN]
  have init : LaunchK a.os a.tidOf a.main z l := ⟨launch,start,init_k0 _ _ _ _ _⟩
  have img : ImageAtLaunch a l launch := T3.image_launch rfl rfl
  have pc := ((image_iff el0_launch).mp img).1
  refine ⟨init,(launchPin_iff init start _ _ ys ks).mpr ⟨pc,?_⟩⟩
  have same : ∀ t : State, {t with mem := (T3.runN a.main t ys ([],[])).init} = t :=
    fun _ => rfl
  exact (congrArg (ImageAtLaunch a l) (same launch)).mpr img

/-- A stale resident byte cannot be masked by correct backing. -/
example (el : s.regs.PSTATE.EL = 0#2) {seg : Seg} (hs : seg ∈ SignerImage.segments)
    {j : Nat} (hj : j < seg.2.2.1) {b : BitVec 8}
    (resident : (userSide s).mem (r.base + BitVec.ofNat 64 (seg.1+j)) = some b)
    (wrong : imageStored hexByteAt r.base SignerImage.segments
      (r.base + BitVec.ofNat 64 (seg.1+j)) ≠ some b) : ¬ ImageAtLaunch r k s := by
  intro img
  have got := ((image_iff el).mp img).2 seg hs j hj
  dsimp only at got
  rw [resident] at got
  exact wrong got.symm

end CertiFFI.Programs.Signer.Runtime.SealCycle
end
