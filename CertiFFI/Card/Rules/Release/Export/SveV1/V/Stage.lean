/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Changed
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Writes
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Exception

open IsaWitness.Std.SveV1 (preempted selectedFrame sveCycleFacts)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem stageControl {real : Type} [SailReal real] {k : DeltaKey}
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      let flags := t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
      (t.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
        (¬ flags → k = .whilelo) ∧
        (∀ i : Fin 31, t.regs.gpr[i.val] ≠ s.regs.gpr[i.val] → k = .cntb ∧ i.val = 6) ∧
        (∀ i : Fin 16, t.regs._P[i] ≠ s.regs._P[i] →
          k = .whilelo ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
        (∀ i : Fin 32, t.regs._Z[i] ≠ s.regs._Z[i] →
          k = .ld1bBi ∧ i.val = (w.extractLsb' 0 5).toNat)) ∨
      (t.regs.PSTATE.EL ≠ EL0 ∧ flags ∧
        t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC) := by
  have hit := maskOfSelection (IsaWitness.Std.SveV1.Libc.selectedAt site.selected)
  obtain ⟨t, ok, _, path⟩ := sveCycleFacts real H matched aligned view k hit
  refine ⟨t, ok, ?_⟩
  by_cases user : t.regs.PSTATE.EL = EL0
  · obtain ⟨obs, pc, _⟩ := selectedFrame H matched aligned view hit ok user
    obtain ⟨g6, g, p, z, pred, vec⟩ := siteWrites H matched aligned view site ok user
    refine .inl ⟨user, obs, pc, fun diff =>
      (changedFlags H matched aligned view site ok user diff).1, ?_, ?_, ?_⟩
    · intro i diff
      exact ⟨Classical.byContradiction fun h => diff (by rw [g h]),
        Classical.byContradiction fun h => diff (g6 i h)⟩
    · intro i diff
      exact ⟨Classical.byContradiction fun h => diff (by rw [p h]),
        Classical.byContradiction fun h => diff (pred i h)⟩
    · intro i diff
      exact ⟨Classical.byContradiction fun h => diff (by rw [z h]),
        Classical.byContradiction fun h => diff (vec i h)⟩
  · right
    rcases path with ⟨none, _⟩ | ⟨obs, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, level, receipt, _⟩ :=
        preempted H matched aligned view ok none
      obtain ⟨addr, flags⟩ := entryFlags receipt
      rw [level]
      exact ⟨level ▸ user, flags, addr⟩
    · obtain ⟨_, _, addr, trace⟩ := siteException H matched site ok obs user
      exact ⟨user, selectedEndFlags (detail := SiteFault k w) (real := real)
        H matched hit trace, addr⟩

end CertiFFI.Card.Rules.Std.SveV1
