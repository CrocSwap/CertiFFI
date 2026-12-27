/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.C.Pattern.Control
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Memory
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Normal
public import IsaWitness.Release.Export.SveCycleFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.Quiet

open IsaWitness.Std.SveV1 (fetchQuery selectedFrame sveCycleFacts)
open IsaWitness.Std.SveV1.Pattern (exceptionFrame)
public section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1 IsaWitness.Std.SveV1.Pattern
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.Std.Translate Exception
set_option autoImplicit false
set_option maxRecDepth 18000
variable {real : Type} [SailReal real] {s final : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor}

theorem retired (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    (k = .whilelo ∨
        (final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V)) ∧
    (∀ i : Fin 31, final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
        k = .cntb ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
    (∀ i : Fin 16, final.regs._P[i] ≠ s.regs._P[i] →
      (k = .whilelo ∨ k = .ptrue) ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
    (∀ i : Fin 32, final.regs._Z[i] ≠ s.regs._Z[i] →
      (k = .dup ∨ k = .ld1bBr ∨ k = .ld1bBi) ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      (final.mem ≠ applyUpdate c.ee s.mem u →
        k = .ld1bBr ∨ k = .ld1bBi ∨ k = .st1bBr ∨ k = .st1bBi) := by
  obtain ⟨obs, pc, drawn, f, x, reach, _, t, _, dec, _, _, _, g, p, z, _, _, _, _, _,
    n, zero, carry, v⟩ := selectedFrame H matched aligned view hit ok user
  obtain ⟨ps, _, gx, _, zx, px, _⟩ := fetchView H reach
  obtain ⟨flags, hg, hp, hz⟩ := normalAt H matched reach hit dec
  refine ⟨obs, pc, ?_, ?_, ?_, ?_, footprint H matched aligned view hit ok obs⟩
  · rcases flags with wh | eq
    · exact .inl wh
    · right
      rw [n, zero, carry, v, eq, ps]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [g, ← gx]; exact hg
  · rw [p, ← px]; exact hp
  · rw [z, ← zx]; exact hz

theorem control (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value) :
    Control real s c k w := by
  obtain ⟨t, ok, kept, path⟩ := sveCycleFacts real H matched aligned view k hit
  refine ⟨t, ok, kept, ?_⟩
  by_cases user : t.regs.PSTATE.EL = EL0
  · exact .inl ⟨user, retired H matched aligned view hit ok user⟩
  right
  rcases path with ⟨absent, _⟩ | ⟨obs, _⟩
  · exact (preempt H matched aligned view ok absent).2
  obtain ⟨g, addr, flags, _⟩ := exceptionFrame H matched hit ok obs user
  exact ⟨user, g, addr, flags⟩

theorem bytes (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u))
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    (hit : w &&& k.desc.mask = k.desc.value) :
    (select w (some (-1)) = some (.extra k) ∧
      ∀ floor, (∃ j, active w floor j = true) → select w floor = some (.extra k)) ∧
    (∀ floor : Option Int, select w floor = some (.extra k) ↔ floor.getD (-1) < k.desc.see) ∧
    Control real s c k w := by
  have view := (sve_pattern_physical H aligned w).mpr
    ⟨pa, u, b0, b1, b2, b3, translated, h0, h1, h2, h3, word⟩
  refine ⟨(fetchQuery hit).2, ?_, control H matched aligned view hit⟩
  intro floor
  exact selectIff.trans ⟨And.right, fun h => ⟨hit, h⟩⟩

end CertiFFI.Card.Rules.Std.SveV1.Pattern
