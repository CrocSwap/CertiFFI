/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Memory.Translation.AsyncMaintained

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section
open IsaWitness
open OSWitness.Deploy.Execution.Assumptions
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Release CertiFFI.Card.Execution.Std.Release IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation
namespace CertiFFI.Card.Execution.Memory.Entry
set_option autoImplicit false

private theorem fold_bytes_outside_local (ws : List (Nat × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)) {a : Nat} (hout : ∀ w ∈ ws, w.1 ≠ a) :
    (ws.foldl (fun acc w => acc.insert w.1 w.2) m).get? a = m.get? a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    have hne : w.1 ≠ a := hout w (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ws, x.1 ≠ a := fun x hx => hout x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    rw [ih (m.insert w.1 w.2) hrest]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      beq_iff_eq, hne, ↓reduceIte]

theorem l1CycleStart357S_of_disjoint_chain [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {canon inv : InventoryWitnesses}
    {c : Cfg} {acc : AccessDescriptor} (f : Nat → State) (n : Nat)
    (h : L1CycleStartPremises357S canon inv (f 0) c acc)
    (step : ∀ j < n, (f (j + 1)).regs = (f j).regs ∧
      ∃ ws : List (Nat × BitVec 8),
        (f (j + 1)).mem = ws.foldl (fun a w => a.insert w.1 w.2) (f j).mem ∧
        (∀ w ∈ ws, ∀ a ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).reads,
          ∀ i < 8, w.1 ≠ a + i) ∧
        (∀ w ∈ ws, ∀ alt ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i))
    (dbg : Debug.Off (f n)) (ram : DataMemoryBacked (f n)) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv (f n) c a := by
  have preserved : ∀ k ≤ n, (f k).regs = (f 0).regs ∧
      WalkBytesKept (f 0) (f k) (f 0).regs._PC acc c ∧ CodeBytesKept (f 0) (f k) c acc := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, d, b⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨r', ws, m, away, code⟩ := step k hk
      rw [r, d.walk] at away code
      refine ⟨r'.trans r, ?_, ?_⟩
      · intro a ha i hi
        rw [m, fold_bytes_outside_local _ _ (fun w hw => away w hw a ha i hi)]
        exact d a ha i hi
      · intro alt ha pa a g p ok i hi
        rw [m, fold_bytes_outside_local _ _ (fun w hw => code w hw alt ha pa a g p ok i hi)]
        exact b alt ha pa a g p ok i hi
  obtain ⟨r, d, b⟩ := preserved n (Nat.le_refl n)
  exact L1CycleStartPremises357S.of_local_memory h r d b dbg ram

end CertiFFI.Card.Execution.Memory.Entry
