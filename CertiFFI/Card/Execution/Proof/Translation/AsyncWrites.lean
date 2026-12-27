/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Translation.AsyncCode
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites

open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section

/-! # User Lane L3A (M8): `AsyncWrites` — single-step and chained disjoint-write transport -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

theorem walkBytesKept_refl (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) :
    WalkBytesKept s s va acc c := fun _ _ _ _ => rfl

theorem codeBytesKept_refl (s : State) (c : Cfg) (acc : AccessDescriptor) :
    CodeBytesKept s s c acc := fun _ _ _ _ _ _ _ _ _ => rfl

theorem walkBytesKept_trans [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s u t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (h1 : WalkBytesKept s u va acc c) (h2 : WalkBytesKept u t va acc c) :
    WalkBytesKept s t va acc c := fun a ha i hi => by
  have ha' : a ∈ (translate c (memOf u) (accessOf acc true) va).reads := by
    rw [h1.walk]; exact ha
  exact (h2 a ha' i hi).trans (h1 a ha i hi)

theorem codeBytesKept_trans [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s u t : State} {acc : AccessDescriptor} {c : Cfg}
    (hr : u.regs = s.regs) (hw : WalkBytesKept s u s.regs._PC acc c)
    (h1 : CodeBytesKept s u c acc) (h2 : CodeBytesKept u t c acc) :
    CodeBytesKept s t c acc := fun alt ha pa a g p ok i hi => by
  have ha' : alt ∈ (translate c (memOf u) (accessOf acc true) u.regs._PC).alts := by
    rw [hr, hw.walk]; exact ha
  exact (h2 alt ha' pa a g p ok i hi).trans (h1 alt ha pa a g p ok i hi)

theorem wordFetch357S_of_disjoint_writes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {c : Cfg} {acc : AccessDescriptor} {ws : List (Nat × BitVec 8)}
    (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i)
    (code : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i)
    (hw : WordFetch357S s c acc) : WordFetch357S t c acc :=
  wordFetch357S_of_local regs (.of_fold mem desc) (.of_fold mem code) hw

theorem wordFetch357S_of_disjoint_chain [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {c : Cfg} {acc : AccessDescriptor} (f : Nat → State) (n : Nat)
    (hw : WordFetch357S (f 0) c acc)
    (step : ∀ j < n, (f (j + 1)).regs = (f j).regs ∧
      ∃ ws : List (Nat × BitVec 8),
        (f (j + 1)).mem = ws.foldl (fun a w => a.insert w.1 w.2) (f j).mem ∧
        (∀ w ∈ ws, ∀ a ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).reads,
          ∀ i < 8, w.1 ≠ a + i) ∧
        (∀ w ∈ ws, ∀ alt ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i)) :
    WordFetch357S (f n) c acc := by
  have preserved : ∀ k ≤ n, (f k).regs = (f 0).regs ∧
      WalkBytesKept (f 0) (f k) (f 0).regs._PC acc c ∧ CodeBytesKept (f 0) (f k) c acc := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, walkBytesKept_refl _ _ _ _, codeBytesKept_refl _ _ _⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, d, b⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨r', ws, m, away, code⟩ := step k hk
      rw [r, d.walk] at away code
      exact ⟨r'.trans r, walkBytesKept_trans d (.of_fold m (by rw [d.walk]; exact away)),
        codeBytesKept_trans r d b (.of_fold m (by rw [r, d.walk]; exact code))⟩
  obtain ⟨r, d, b⟩ := preserved n (Nat.le_refl n)
  exact wordFetch357S_of_local r d b hw

end CertiFFI.Card.Execution.Proof.Translation
