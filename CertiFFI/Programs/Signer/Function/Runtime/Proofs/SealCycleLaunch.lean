/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.HistoryLaunch
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.ImageStoredSigner

public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Abi (imageStored Seg)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Linux (LinuxK)
open IsaWitness.Std (State)
set_option autoImplicit false

variable {r : LaunchRecord} {k : LinuxK} {s : State} {x : RealRun}

/-- The concrete signer uses hexByteAt, including its optional result.
Test the exact stored image at every address in each mapped segment.
No assumption about bytes outside those segments is required. -/
theorem image_iff (el : s.regs.PSTATE.EL = 0#2) :
    ImageAtLaunch r k s ↔
    s.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff ∧
    ∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.2.1 →
      let va := r.base + BitVec.ofNat 64 (seg.1 + j)
      ((userSide s).mem va <|> k.stored va) = imageStored hexByteAt r.base SignerImage.segments va := by
  have pc := CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s el
  constructor
  · rintro ⟨file,tail,entry⟩
    refine ⟨pc.symm.trans entry,?_⟩
    intro seg hs j hj
    dsimp only
    by_cases hf : j < seg.2.1
    · rw [signer_imageStored_file _ hs hf]
      exact file seg hs j hf
    · have le := Nat.le_of_not_lt hf
      rw [signer_imageStored_tail _ hs le hj]
      exact tail seg hs j le hj
  · rintro ⟨entry,stored⟩
    refine ⟨?_,?_,pc.trans entry⟩
    · intro seg hs j hj
      have fit : ∀ a ∈ SignerImage.segments, a.2.1 ≤ a.2.2.1 := by decide
      exact (stored seg hs j (Nat.lt_of_lt_of_le hj (fit seg hs))).trans
        (signer_imageStored_file _ hs hj)
    · intro seg hs j hf hj
      exact (stored seg hs j hj).trans (signer_imageStored_tail _ hs hf hj)

/-- Concrete, nonempty byte checks for both arms. The entry PC is
verified independently of the launch implication. -/
theorem signerPin (launch : LaunchK r.os r.tidOf r.main x k)
    (start : x.start r.main = some s)
    (entry : s.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff)
    (bytes : ∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.2.1 →
      let va := r.base + BitVec.ofNat 64 (seg.1 + j)
      let mem := (userSide {s with mem := x.init}).mem va
      ∃ b, imageStored hexByteAt r.base SignerImage.segments va = some b ∧
        (mem = some b ∨ (mem = none ∧ k.stored va = some b)))
    (ys : List State) (ks : List LinuxK) :
    s.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff ∧
    LaunchPin r.vvar r.vdso r.fa r.main (r.base + BitVec.ofNat 64 SignerImage.entryOff)
      (ImageAtLaunch r) x k ys ks := by
  refine (launchPin_iff launch start _ _ ys ks).mpr ⟨entry,?_⟩
  refine (image_iff (s := {s with mem := x.init}) (launch_el0 (s := s) launch start)).mpr ⟨entry,?_⟩
  intro seg hs j hj
  obtain ⟨b,stored,present|⟨absent,backed⟩⟩ := bytes seg hs j hj
  · dsimp only
    rw [stored,present]
    rfl
  · dsimp only
    rw [stored,absent,backed]
    rfl

end CertiFFI.Programs.Signer.Runtime.SealCycle
end
