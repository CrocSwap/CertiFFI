/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.WordFromFlat

open IsaWitness.Release.Export.Proof (altWord_of_fetch flatWordAt_eq_fetch)
open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.Proof
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

theorem altWord_eq_flat [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (hal : s.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        readWordLE (applyUpdate c.ee s.mem alt.update) pa = flatWordAt f s.regs._PC :=
  altWord_of_fetch h (P := fun w => w = flatWordAt f s.regs._PC) hal
    (fun _ hw => (flatWordAt_eq_fetch f hr hm hw).symm)

end CertiFFI.Card.Execution.Proof.Entry
