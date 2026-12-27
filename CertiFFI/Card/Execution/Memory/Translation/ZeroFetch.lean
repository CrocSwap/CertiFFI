/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Cycle.Export.UserZero
public import CertiFFI.Card.Execution.Memory.Translation.AsyncRun

open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation

namespace CertiFFI.Card.Execution.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}

open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof in
theorem RunPremises.of_zero_image {base : BitVec 56} {n : Nat}
    (h : RunPremises s c acc) (z : Effects.ZeroImage base n s t)
    (desc : ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a :=
  IsaWitness.Std.Release.RunPremises.of_local_change h z.2.2.1 (Effects.WalkBytesKept.of_zero z desc) (Effects.CodeBytesKept.of_zero z code)

end CertiFFI.Card.Execution.Std.Release
