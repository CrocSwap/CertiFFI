/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Release.Export.SveV1.V.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Compare

open IsaWitness.Std.SveV1 (selectedFrame)
public section
open CertiFFI.Card.Rules.Std.SveV1.Libc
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

theorem changedFlags (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (changed : ¬ (final.regs.PSTATE.N = s.regs.PSTATE.N ∧
      final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧ final.regs.PSTATE.C = s.regs.PSTATE.C ∧
      final.regs.PSTATE.V = s.regs.PSTATE.V)) :
    k = .whilelo ∧ ∃ (rn : BitVec 5) (pd : BitVec 4),
      w = Whilelo.encode ⟨0, 2, 1, rn, pd⟩ ∧
      let ps := (IntKit.setNZCV (stageFlags rn s.regs) s.regs).PSTATE
      (final.regs.PSTATE.N, final.regs.PSTATE.Z, final.regs.PSTATE.C, final.regs.PSTATE.V) =
        (ps.N, ps.Z, ps.C, ps.V) := by
  have sel := IsaWitness.Std.SveV1.Libc.selectedAt site.selected
  obtain ⟨_, _, drawn, f, x, reach, _, t, _, dec, _, _, _, _, _, _, _, _, _, _, pre,
    n, zero, c, v⟩ := selectedFrame H matched aligned view (maskOfSelection sel) ok user
  have diff (same : t.regs.PSTATE = x.regs.PSTATE) : False := by
    apply changed
    rw [n, zero, c, v, same]
    exact pre
  rcases site.cases with ⟨rfl, _⟩ | ⟨rfl, rn, pd, rfl⟩ |
    ⟨rfl, a, rfl, baseReg⟩ | ⟨rfl, a, rfl, baseReg, width⟩
  · obtain ⟨mt, enc⟩ := reachedMatch H matched reach
    obtain ⟨_, _, _, eq, _⟩ :=
      cntbValue sel ((reachedReady H reach).1 _) (reachedPhase H reach).1 enc mt dec
    exfalso
    apply diff
    rw [eq]
    unfold IsaWitness.Std.Forms.AddSubShift.writeX64
    split <;> rfl
  · refine ⟨rfl, rn, pd, rfl, ?_⟩
    rw [n, zero, c, v]
    exact whileloSiteFlags rn pd H matched reach dec
  · obtain ⟨_, eq⟩ := (loadSitePath (real := real) a baseReg H matched reach).1 t dec
    exact (diff (by rw [eq]; rfl)).elim
  · have eq := (storeSitePath (real := real) a baseReg width H matched reach).1 t dec
    exact (diff (by rw [eq]; rfl)).elim

end CertiFFI.Card.Rules.Std.SveV1
