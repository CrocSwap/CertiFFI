/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.Backed

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem readable_mapping : el0ReadPA? st 0#64 = some 0x20000 := by
  unfold el0ReadPA?
  rw [mem]
  decide +kernel

/-- Even the readable page is separated from every descriptor, including walks
that stop before reaching a leaf. -/
theorem read_separation (x y : BitVec 64) (c : Cfg) (pa : Nat)
    (hp : el0ReadPA? st x = some pa) (hc : cfgAt st y = some c)
    (r : Nat) (hr : r ∈ (c.walkFrom (memOf st) y 4 c.startLevel c.tableBase0 {}).1) :
    r + 8 ≤ pa := by
  obtain ⟨l, hl, _, bound, aligned⟩ := (walk_good (layout y c hc) y).1 r hr
  unfold el0ReadPA? at hp
  cases hx : cfgAt st x with
  | none => rw [hx] at hp; cases hp
  | some d =>
    rw [hx] at hp
    change (okResult (translate d (memOf st) readAccess x)).bind
      (fun p => some p.1) = some pa at hp
    unfold okResult at hp
    split at hp
    · rename_i p attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p attrs ng gp, upd⟩ : Alt) ∈ (translate d (memOf st) readAccess x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      have hpage := chain_ok_page (layout x d hx) hm rfl
      unfold tbM at bound
      omega
    · cases hp

/-- This W11 code page has real EL0 reads. AP=11 prevents EL0 writes. -/
theorem split_map_sat :
    ∃ s, DescDisjoint s ∧ DataMemoryBacked s ∧ El0PAInjOn s (fun _ => True) ∧
      el0ReadPA? s 0#64 = some 0x20000 ∧ ∀ va, el0WritePA? s va = none := by
  refine ⟨st, ?_, dataBacked, ?_, readable_mapping, noWrite⟩
  · intro va _ _ _ hp
    rw [noWrite] at hp
    contradiction
  · intro va _ _ _ _ hp
    rw [noWrite] at hp
    contradiction

end CertiFFI.Card.Tests.State.W11
