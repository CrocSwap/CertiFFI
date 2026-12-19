/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleTop
public import IsaWitness.ModelIface.Arch.Export.QuietPoll

/-!
# `Release.TwoRun.CycleTopNS`: the whole cycle without an SError premise (CT0 B4)

`topLevel_spair_ns` is `topLevel_spair` with its `hserr` premise (the SError entry pairs) replaced
by `hns`: from an `S.sinv` state the interrupt-caught block `resetCheck; userBody` raises no SError
(the form `userBody_noSError_*` discharge; stated inline, so this is
`UserView.AvoidsSErrorAt`). The handler is then reached only with a non-SError exception
(`SPairAt.tryCatch_ns`), which returns (a taken exception) or is rethrown.

`hpoll_of_quiet`: `topLevel_spair`'s `hpoll` from `QuietPoll.takePending_quiet`. This puts
`Debug.UserCtx`, `FEAT_NMI = false` and `QuietPend` (no interrupt pending) into `S.sinv`, i.e.
`hpoll` forces `QuietPend` into the state invariant (claim condition `CC-TR-IRQPUBLIC`; the note
reviewer-2 asked for on `CycleTop`). Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- `sailTryCatch` pairs when the body raises no SError at `s`: the handler is needed only at
non-SError exceptions. -/
theorem SPairAt.tryCatch_ns {er : Event → Event} {α β : Type} {Se Se₂ S' : SLab}
    {V : α → β → Prop} {m : SailM α} {m' : SailM β} {h : exception → SailM α}
    {h' : exception → SailM β} {s s' : State} (hle : Se.Le Se₂)
    (hm : SPairAt er Se S' V m m' s s')
    (hA : ∀ (i : Bool) (t : State), m s ≠ .error (.User (.Error_SError i)) t)
    (hh : ∀ e t t', (∀ i, e ≠ .Error_SError i) → SLow Se t t' →
      SPairAt er Se₂ S' V (h e) (h' e) t t') :
    SPairAt er Se₂ S' V (sailTryCatch m h) (sailTryCatch m' h') s s' := by
  unfold SPairAt at hm ⊢
  show SResRel er Se₂ S' V s s' (EStateM.tryCatch m _ s) (EStateM.tryCatch m' _ s')
  simp only [EStateM.tryCatch]
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm
    | error e t' => rw [h₁, h₂] at hm; exact hm.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm.elim
    | error e' t' =>
      rw [h₁, h₂] at hm
      obtain ⟨rfl, ho, hl⟩ := hm
      cases e with
      | User u =>
        have hne : ∀ i, u ≠ .Error_SError i := by
          rintro i rfl
          exact hA i t h₁
        exact SResRel.prefix ho (hh u _ _ hne hl)
      | _ => exact ⟨rfl, ho, hle _ _ hl⟩

/-- The top handler at a non-SError exception: a taken exception returns, another is rethrown. -/
theorem topHandler_spair_ns {er : Event → Event} {S S' : SLab} (hle : S.Le S')
    (e : exception) (he : ∀ i, e ≠ .Error_SError i) {u u' : State} (h : SLow S u u') :
    SPairAt er S S' Eq (topHandler e) (topHandler e) u u' := by
  cases e with
  | Error_SError i => exact absurd rfl (he i)
  | Error_ExceptionTaken _ => exact SPairAt.pure rfl (hle _ _ h)
  | _ => exact ⟨rfl, SameObs.nil rfl rfl, h⟩

/-- **B4.** `__TopLevel` pairs from `S` to `S'`, with no SError on the caught block in place of
`topLevel_spair`'s SError-entry premise. -/
theorem topLevel_spair_ns [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    {real : Type} [SailReal real] {er : Event → Event} {S S' : SLab} (hle : S.Le S')
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (htme : ∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false)
    (hpoll : ∀ req s, S.sinv s → ∃ t, TakePendingInterrupts req s = .ok false t)
    (hchoice : ∀ req, TpiChoicePair S req)
    (hbtt : ∀ s, S.sinv s → BttNotReset s.regs)
    (hbody : SPairM er S S S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()))
    (hns : ∀ s, S.sinv s → ∀ (i : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) s ≠
        .error (.User (.Error_SError i)) r) :
    SPairM er S S S' Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ()) := by
  intro s s' hs
  unfold SPairAt
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s (hoff s hs.2.1),
    IsaWitness.Export.S3V2Surge.topLevel_eq real s' (hoff s' hs.2.2)]
  refine SPairAt.bind (cycleDraws_spair s s' hs) ?_
  intro req req' t t' hr ht
  subst hr
  obtain ⟨u, hu⟩ := hpoll req t ht.2.1
  obtain ⟨u', hu'⟩ := hpoll req t' ht.2.2
  have hp := takePending_spair_instr (er := er) (Se := S) huser htme (hchoice req) ht hu hu'
  have hsu : S.sinv u := by
    have q := hp
    unfold SPairAt at q
    rw [hu, hu'] at q
    exact q.2.2.2.1
  unfold interruptCatch
  refine SPairAt.tryCatch_ns (SLab.Le.refl S) ?_ ?_
    (fun e u u' he h => topHandler_spair_ns hle e he h)
  · refine SPairAt.bind_ok hp hu hu' ?_
    intro hl
    simp only [Bool.not_false, ↓reduceIte]
    refine SPairAt.bind (resetCheck_spair hbtt u u' hl) ?_
    intro _ _ v v' _ hv
    rw [userBody_eq]
    exact hbody v v' hv
  · intro i r hr
    simp only [bind, EStateM.bind, hu, Bool.not_false, ↓reduceIte] at hr
    exact hns u hsu i r hr

/-- `hpoll` from `QuietPoll.takePending_quiet`: with `UserCtx`, no FEAT_NMI and no interrupt
pending in `S.sinv`, the poll returns `false`. -/
theorem hpoll_of_quiet [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {S : SLab}
    (hq : ∀ s, S.sinv s → Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs) :
    ∀ req s, S.sinv s → ∃ t, TakePendingInterrupts req s = .ok false t := by
  intro req s hs
  obtain ⟨hu, hn, hp⟩ := hq s hs
  obtain ⟨t, ht, -⟩ :=
    IsaWitness.ModelIface.Arch.Export.QuietPoll.takePending_quiet s req hu hn hp
  exact ⟨t, ht⟩

end CertiFFI.Card.Rules.Release.TwoRun
