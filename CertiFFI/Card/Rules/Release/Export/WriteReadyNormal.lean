/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
/-! Non-ordered GPR writes to Normal memory, including half-aligned pairs. -/
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope bit55_of)
@[expose] public noncomputable section
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
namespace CertiFFI.Card.Rules.Release.Export.WriteReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.ReadReadyView IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem translate_write_eq (c : Translate.Cfg) (m : PhysMem) (x : BitVec 64)
    (hn : ∀ (level a : Nat) (d : BitVec 64) (t : TablePerms),
      (translate c m ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t) →
        (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false) :
    translate c m ⟨false, false, true, false⟩ x = translate c m ⟨false, false, true, true⟩ x := by
  have hv : c.vaOutOfRange ⟨false, false, true, false⟩ x =
      c.vaOutOfRange ⟨false, false, true, true⟩ x := rfl
  have ha : ∀ dn, c.attrs ⟨false, false, true, false⟩ dn = c.attrs ⟨false, false, true, true⟩ dn :=
    fun _ => rfl
  have hvR : c.vaOutOfRange ⟨false, true, false, true⟩ x =
      c.vaOutOfRange ⟨false, false, true, true⟩ x := rfl
  unfold translate at hn ⊢
  rw [hvR] at hn
  rw [hv]
  simp only [ha]
  split
  · rfl
  · rename_i hif
    rw [ite_eq_right hif] at hn
    generalize c.walkFrom m x 4 c.startLevel c.tableBase0 {} = W at hn ⊢
    obtain ⟨reads, w⟩ := W
    cases w with
    | error e => rfl
    | ok q =>
      obtain ⟨level, a, d, t⟩ := q
      have hd : (c.attrs ⟨false, false, true, true⟩ d.toNat).device = false := hn level a d t rfl
      simp only [hd, Bool.and_false, Bool.false_and]

theorem writePlan_normal {s : State} {va : BitVec 64} {n : Nat}
    (hn : ∀ i < n, NormalLeaf s (va + BitVec.ofNat 64 i))
    (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :
    ArchExport.Mem.Store.writePlan s va n = some (wPlan s va n) := by
  have one (i : Nat) (hi : i < n) :
      ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n) =
        some ((el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)) := by
    have he : ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n) =
        el0Write? s (va + BitVec.ofNat 64 i) := by
      unfold ArchExport.Mem.Store.writeAt? el0Write?
      cases hc : cfgAt s (va + BitVec.ofNat 64 i) with
      | none => rfl
      | some c =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases isAligned va n
        · rw [translate_write_eq c _ _ (hn i hi c hc)]
        · rfl
    rw [he]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hw i hi)
    rw [hv]
    rfl
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < n) :
      xs.mapM (fun i => ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i)
          (isAligned va n)) =
        some (xs.map fun i => (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.mapM_cons, one i (bound i List.mem_cons_self),
        ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
      rfl
  exact aux _ (fun _ h => List.mem_range.mp h)

theorem writeReady_normal {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair hi : Bool} (hb : DataMemoryBacked s) (M : MemPremises s)
    (A : ArchExport.Mem.Store.DataStoreAcc acc) (hk : AccScope acc) (hm : MachineScope s acc)
    (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome)
    (hnl : ∀ i < n, NormalLeaf s (va + BitVec.ofNat 64 i))
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pairSize : pair = true → (n = 8 ∨ n = 16) ∧ hi = false)
    (hn : va.toNat + n ≤ 2 ^ 55) :
    Leak.WriteReady s va acc n pair hi := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hb.cfg va)
  have scope := inScope_of_view hb hk hm A hc hn
  have scope0 : InScope s va acc c := by
    simpa using scope 0 (by rcases size with h|h|h|h|h <;> omega)
  exact ⟨c, wPlan s va n, scope0, A, M, size, pairSize, scope, writePlan_normal hnl hw,
    planOk_of_view hb hw, hb.littleEndian _, fun h => by simp [plain] at h, by omega,
        bit55_of (by omega)⟩

end CertiFFI.Card.Rules.Release.Export.WriteReadyView
