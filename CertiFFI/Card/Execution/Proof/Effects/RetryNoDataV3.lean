/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.SeeRetryInv
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.Run
public import IsaWitness.Forms.Export.InstructionData.Api

/-! # User L2 (M10) A SEE raise preserves the event log before retry. -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Effects
namespace CertiFFI.Card.Execution.Proof.Effects
set_option autoImplicit false

private theorem skip_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events := by
  unfold skipState
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem clean_events (hP : PrimNoSee) {p : Prog} (hp : Prog.SeeClean p) :
    p.DrawsSafe → ∀ {s t : State} {e : exception}, p.run s = .error (.User e) t →
      IsSEE e = true → t.events = s.events := by
  induction hp with
  | done => intro _ s t e h; cases h
  | setRegsSee _ _ ih =>
    intro hD s t e h hs; rw [run_setRegs_l2] at h
    have same := ih hD h hs
    exact same
  | setRegs hk =>
    intro hD s t e h hs; rw [run_setRegs_l2] at h
    exact absurd hs (by rw [hk.run hP hD h]; decide)
  | bump _ ih =>
    intro hD s t e h hs; rw [run_bump_l2] at h
    have same := ih hD h hs
    exact same
  | @skip ks k _ ih =>
    intro hD s t e h hs; rw [run_skip_l2] at h
    exact (ih hD h hs).trans (skip_events _ _)
  | peek _ ih => intro hD s t e h hs; rw [run_peek_l2] at h; exact ih _ (hD _) h hs
  | @choose α site u k _ ih =>
    intro hD s t e h hs
    simp only [Prog.DrawsSafe] at hD
    -- a safe draw is pure: it succeeds and leaves the (bumped) state unchanged
    obtain ⟨v0, hv0⟩ := undef_pure_l2 u hD.1 (nextLabel site s) (bumpState site s)
    change EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run) (bumpState site s) = _
      at h
    unfold EStateM.bind at h
    rw [hv0] at h
    exact ih v0 (hD.2 v0) (s := bumpState site s) h hs
  | test _ _ iht ihe =>
    intro hD s t e h hs; simp only [Prog.DrawsSafe] at hD; rw [run_test_l2] at h
    split at h
    · exact iht hD.1 h hs
    · exact ihe hD.2 h hs
  | @call α c k hq hk =>
    intro hD s t e h hs
    change EStateM.bind (c s).run (fun v => (k v).run) s = _ at h
    unfold EStateM.bind at h
    cases hc : (c s).run s with
    | ok v s' => rw [hc] at h; exact absurd hs (by rw [(hk v).run hP (hD v) h]; decide)
    | error e' t' =>
      rw [hc] at h; cases h
      exact absurd hs (by rw [hP.call (c s) (hq s) _ _ _ hc]; decide)
  | raise => intro _ s t e h _; cases h; rfl

public theorem seeRaised_events {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) {inv : InventoryWitnesses}
    (hP : PrimNoSee) (clean : CanonSeeClean I.inventory)
    {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypG I.inventory inv s c acc) {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hc : cs ∈ d.witness.spec.cases) {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    r.events = x.events := by
  refine clean_events hP (clean.clean _ _ (H.invCanon _ _ d.inInv) real cs hc d.fields)
    ?_ hrun see
  have safe : ∀ f W, I.inventory f = some W → ∀ c ∈ W.spec.cases,
      ∀ x, (c.prog real x).DrawsSafe := by
    intro f W h
    unfold IsaWitness.Forms.Api.Instance.inventory at h
    split at h
    · rename_i data hd
      cases h
      exact fun c hc x => (I.valid _ data hd).drawsSafe_ok c hc real x
    · cases h
  exact safe _ _ (H.invCanon _ _ d.inInv) cs hc d.fields

end CertiFFI.Card.Execution.Proof.Effects
