/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import CertiFFI.Card.Execution.Proof.Translation.FlatOutsideRange
public import CertiFFI.Card.Execution.Proof.Translation.AsyncFlatCode

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]

variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]


theorem word357_of_flat_range {canon inv : InventoryWitnesses} {s t : State} {c c' : Translate.Cfg}
    {acc acc' : AccessDescriptor} {ws : List (Nat × BitVec 8)} {base len : Nat}
    (w : WordPremises357S canon inv s c acc) (hrunS : RunPremises s c acc) (hrunT : RunPremises t
        c' acc')
    (regs : t.regs = s.regs) (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dis : ReadDescDisjoint s) (visible : ∀ w ∈ ws, ∃ v, Translate.el0ReadPA? s v = some w.1)
    (inr : ∀ w ∈ ws, base ≤ w.1 ∧ w.1 < base + len)
    (out : ∀ i : Fin 4, ∀ pa, Translate.el0ReadPA? s (s.regs._PC + BitVec.ofNat 64 i.val) = some pa
        →
      pa < base ∨ base + len ≤ pa)
    (f : BitVec 64 → BitVec 8) (hal : s.regs._PC.toNat % 4 = 0)
    (hrS : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hmS : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (hrT : ∀ i : Fin 4, ReadableLeaf t (s.regs._PC + BitVec.ofNat 64 i.val))
    (mapped : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts, ∃ pa a g p,
      alt.outcome = .ok pa a g p) :
    WordPremises357S canon inv t c' acc' :=
  word357_of_flat_mapped w hrunS hrunT regs f hal hrS hmS hrT
    (flatRead_outside_range regs mem dis visible inr out f hmS) mapped

end CertiFFI.Card.Execution.Proof.Translation
