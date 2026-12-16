/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Cycle.Reach
public import IsaWitness.Base.Interface.FormSchema
/-!
# An effect program keeps the locations outside its writes (M1a P3, Doug D1706)

A form's case program (`Prog`) changes registers only through its `setRegs` footprints
(`Prog.Writes`, each footprint framed by `Prog.FramesOK`) and its calls (`CallFrames` per kind).
Draws (`choose`) are pure when safe; `bump`/`skip` change only the draw counters. So on every
result, normal or exception, a location disjoint from all of these keeps its value.

The per-form facts this needs (`FramesOK`, safe draws) are IsaWitness's for its inventory
(`Cycle/Export/S3.lean` `framesOk_of_instance`, `drawsSafe_of_instance`); draw purity is the
hypothesis `hpure` here, discharged with them in P5.
-/
@[expose] public section
namespace CertiFFI.Generic.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

theorem skipSites_regs : ∀ (ks : List Nat) (s : State),
    ∃ s', (skipSites ks : SailM Unit) s = .ok () s' ∧ s'.regs = s.regs
  | [], s => ⟨s, rfl, rfl⟩
  | k :: ks, s => by
    obtain ⟨s', h, e⟩ := skipSites_regs ks
      { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }
    exact ⟨s', h, e⟩

/-- **P3.** A program run keeps every location `l` disjoint from its writes and its calls'
frames, on every result. -/
theorem prog_agree {ws : List Loc} {cs : List CallKind} {l : Loc}
    (hl : ∀ w ∈ ws, w.overlaps l = false) (hcf : ∀ k ∈ cs, CallFrames k ws)
    (hpure : ∀ {α : Type} (u : Undef α), u.Safe → u.Pure) :
    ∀ {p : Prog}, p.Writes ws → p.Calls cs → p.FramesOK → p.Safe →
      ∀ s, Agree [l] s.regs (resultState (p.run s)).regs := by
  intro p hw
  induction hw with
  | done => intro _ _ _ s; exact agree_refl
  | @setRegs g fp k hfp _ ih =>
    intro hc hfo hs s
    cases hc with | setRegs hc => cases hfo with | setRegs hfr hfo => cases hs with | setRegs hs =>
    have e : (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl
    rw [e]
    exact agree_trans (agree_of_frames (hfr s) (fun w hw => hl w (hfp w hw)) s.regs)
      (ih hc hfo hs { s with regs := g s s.regs })
  | @bump site k _ ih =>
    intro hc hfo hs s
    cases hc with | bump hc => cases hfo with | bump hfo => cases hs with | bump hs =>
    exact ih hc hfo hs { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
  | @skip ks k _ ih =>
    intro hc hfo hs s
    cases hc with | skip hc => cases hfo with | skip hfo => cases hs with | skip hs =>
    obtain ⟨s', h, e⟩ := skipSites_regs (ks s.regs) s
    have run : (Prog.skip ks k).run s = k.run s' := by
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]
    rw [run, ← e]
    exact ih hc hfo hs s'
  | @peek α f k _ ih =>
    intro hc hfo hs s
    cases hc with | peek hc => cases hfo with | peek hfo => cases hs with | peek hs =>
    exact ih (f s.regs) (hc _) (hfo _) (hs _) s
  | @choose α site u k _ ih =>
    intro hc hfo hs s
    cases hc with | choose hc => cases hfo with | choose hfo => cases hs with | choose hu hs =>
    let s1 : State := { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
    obtain ⟨v, hv⟩ := hpure u hu (.occ site (s.choiceOcc.getD site 0)) s1
    have run : (Prog.choose site u k).run s = (k v).run s1 := by
      have hocc : (PreSail.occLabel site : SailM ChoiceLabel) s =
          .ok (.occ site (s.choiceOcc.getD site 0)) s1 := rfl
      simp only [Prog.run, bind, EStateM.bind, hocc, hv]
    rw [run]
    exact ih v (hc v) (hfo v) (hs v) s1
  | @test c t e _ _ iht ihe =>
    intro hc hfo hs s
    cases hc with | test hct hce => cases hfo with | test hft hfe => cases hs with | test hst hse =>
    by_cases h : c s = true
    · have run : (Prog.test c t e).run s = t.run s := by simp [Prog.run, bind, EStateM.bind, get,
        getThe, MonadStateOf.get, EStateM.get, h]
      rw [run]; exact iht hct hft hst s
    · have run : (Prog.test c t e).run s = e.run s := by simp [Prog.run, bind, EStateM.bind, get,
        getThe, MonadStateOf.get, EStateM.get, h]
      rw [run]; exact ihe hce hfe hse s
  | @call α c k _ ih =>
    intro hc hfo hs s
    cases hc with | call hk hc => cases hfo with | call hfo => cases hs with | call _ hs =>
    have fr := hcf _ (hk s) (c s) rfl s l hl
    cases hr : ((c s).run : SailM α) s with
    | ok v s' =>
      have run : (Prog.call c k).run s = (k v).run s' := by
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hr]
      rw [run]; rw [hr] at fr
      exact agree_trans fr (ih v (hc v) (hfo v) (hs v) s')
    | error err s' =>
      have run : (Prog.call c k).run s = .error err s' := by
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hr]
      rw [run]; rw [hr] at fr; exact fr
  | raise => intro _ _ _ s; exact agree_refl

end CertiFFI.Generic.Cycle
end
