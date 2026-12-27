/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Release.Export.SveV1.V.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Compare

open IsaWitness.Std.SveV1 (selectedFrame)
public section
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Decode.FormsStep
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {real : Type} [SailReal real] {s final : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor}

theorem siteWrites (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    (∀ i : Fin 31, i.val ≠ 6 → final.regs.gpr[i.val] = s.regs.gpr[i.val]) ∧
    (k ≠ .cntb → final.regs.gpr = s.regs.gpr) ∧
    (k ≠ .whilelo → final.regs._P = s.regs._P) ∧
    (k ≠ .ld1bBi → final.regs._Z = s.regs._Z) ∧
    (∀ i : Fin 16, i.val ≠ (w.extractLsb' 0 4).toNat → final.regs._P[i] = s.regs._P[i]) ∧
    (∀ i : Fin 32, i.val ≠ (w.extractLsb' 0 5).toNat → final.regs._Z[i] = s.regs._Z[i]) := by
  have sel := IsaWitness.Std.SveV1.Libc.selectedAt site.selected
  obtain ⟨_, _, drawn, f, x, reach, _, t, _, dec, _, _, _, g, p, z, _⟩ :=
    selectedFrame H matched aligned view (maskOfSelection sel) ok user
  obtain ⟨_, _, gx, _, zx, px, _⟩ := fetchView H reach
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1
  have phase := (reachedPhase H reach).1
  rw [g, p, z, ← gx, ← px, ← zx]
  rcases site.cases with ⟨rfl, dest⟩ | ⟨rfl, _⟩ |
    ⟨rfl, a, rfl, baseReg⟩ | ⟨rfl, a, rfl, baseReg, width⟩
  · obtain ⟨_, hp, hz, hg⟩ := cntbFrame sel (ready _) phase enc mt dec
    rw [dest] at hg
    rw [hp, hz]
    exact ⟨hg, fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨hg, hz, hp⟩ := whileloFrame sel (ready _) phase enc mt dec
    rw [hg, hz]
    exact ⟨fun _ _ => rfl, fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl, hp,
      fun _ _ => rfl⟩
  · obtain ⟨val, eq⟩ := (loadSitePath (real := real) a baseReg H matched reach).1 t dec
    rw [eq, Ld1bBi.field_zt]
    refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim,
      fun _ _ => rfl, ?_⟩
    intro i other
    change (x.regs._Z.set (Ld1bBi.zt a) val)[i.val] = _
    apply Vector.getElem_set_ne <;>
      first | exact other | exact Ne.symm other | exact i.isLt | exact (Ld1bBi.zt a).isLt
  · rw [(storeSitePath (real := real) a baseReg width H matched reach).1 t dec]
    exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩

end CertiFFI.Card.Rules.Std.SveV1
