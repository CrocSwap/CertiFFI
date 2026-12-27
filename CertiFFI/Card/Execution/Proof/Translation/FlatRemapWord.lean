/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.WordFromFlat

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.Proof (altWord_of_fetch flatWordAt_eq_fetch wordPremises_of_flat)
open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]


theorem word357_of_flat_remap {canon inv : InventoryWitnesses} {s t : State} {c c' : Translate.Cfg}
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
    (ex : ∃ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts, ∃ pa a g p,
      alt.outcome = .ok pa a g p) :
    WordPremises357S canon inv t c' acc' := by
  obtain ⟨alt, ha, pa, a, g, p, ok⟩ := ex
  have e := altWord_of_fetch hrunS hal
    (fun _ hw => (flatWordAt_eq_fetch f hrS hmS hw).symm) alt ha pa a g p ok
  have hcl := w.classified alt ha pa a g p ok
  rw [e] at hcl
  cases hk : classifyForm (flatWordAt f s.regs._PC) with
  | none => exact absurd hk hcl
  | some k =>
    have hw := w.witnessed alt ha pa a g p ok k (by rw [e]; exact hk)
    have hd := w.noLdxpDefect alt ha pa a g p ok
    have hi := w.noImpDefSys alt ha pa a g p ok
    have hesb := w.esbCfg alt ha pa a g p ok
    have h357 := w.word357 alt ha pa a g p ok
    rw [e] at hd hi hesb h357
    have pc : t.regs._PC = s.regs._PC := by rw [regs]
    obtain ⟨wp, hP⟩ := wordPremises_of_flat (P := WordOK357S) hrunT f (by rw [pc]; exact hal)
      (fun i => by rw [pc]; exact hrT i) (fun i b h => by rw [pc] at h ⊢; exact hmT i b h)
      (by rw [pc]; exact ⟨k, hk, hw⟩) (by rw [pc]; exact hd) (by rw [pc]; exact hi)
      (by rw [pc, regs]; exact hesb) (by rw [regs]; exact w.ls64Out) w.invCanon (by rw [pc]; exact
          h357)
    exact ⟨wp, hP⟩

end CertiFFI.Card.Execution.Proof.Translation
