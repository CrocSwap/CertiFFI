/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import CertiFFI.Card.Execution.Proof.Translation.FlatRemapWord

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false


theorem translate_alts_ne_nil (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) :
    (translate c m acc va).alts ≠ [] := by
  unfold translate
  split
  · simp
  · generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = r
    obtain ⟨reads, w⟩ := r
    cases w with
    | error e => simp
    | ok v =>
      obtain ⟨level, a, d, t⟩ := v
      simp only
      repeat' split
      all_goals simp

variable [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]

theorem word357_of_flat_mapped {canon inv : InventoryWitnesses} {s t : State} {c c' : Translate.Cfg}
    {acc acc' : AccessDescriptor} (w : WordPremises357S canon inv s c acc) (hrunS : RunPremises s c
        acc)
    (hrunT : RunPremises t c' acc') (regs : t.regs = s.regs) (f : BitVec 64 → BitVec 8)
    (hal : s.regs._PC.toNat % 4 = 0)
    (hrS : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hmS : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (hrT : ∀ i : Fin 4, ReadableLeaf t (s.regs._PC + BitVec.ofNat 64 i.val))
    (hmT : ∀ i : Fin 4, ∀ b, el0ReadByte? t (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (mapped : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts, ∃ pa a g p,
      alt.outcome = .ok pa a g p) :
    WordPremises357S canon inv t c' acc' := by
  obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ (translate_alts_ne_nil c (memOf s) (accessOf acc
      true) s.regs._PC)
  exact word357_of_flat_remap w hrunS hrunT regs f hal hrS hmS hrT hmT ⟨alt, ha, mapped alt ha⟩

end CertiFFI.Card.Execution.Proof.Translation
