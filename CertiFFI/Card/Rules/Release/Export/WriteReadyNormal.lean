/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
/-! Non-ordered GPR writes to Normal memory, including half-aligned pairs. -/
open IsaWitness.Release.Export.WriteReadyView (planOk_of_view wPlan writePlan_normal)
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope bit55_of)
@[expose] public noncomputable section
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.ReadReadyView
namespace CertiFFI.Card.Rules.Release.Export.WriteReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.ReadReadyView IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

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
