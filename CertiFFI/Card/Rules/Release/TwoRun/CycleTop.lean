/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RunPair
public import IsaWitness.Release.Export.TwoRunWord
public import IsaWitness.Cycle.Export.S3V2Surge
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleDecode
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleDraws
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleEnd
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleMid
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CyclePending
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.CycleReset
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.ProfileOff
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue

/-!
# `Release.TwoRun.CycleTop`: the whole cycle and the user step (CT0 B1)

`topLevel_spair`: `__TopLevel` pairs from `S` to `S'`. Under `Debug.Off` the cycle is
`cycleDraws; interruptCatch req (resetCheck; userBody)` (`IsaWitness.Export.S3V2Surge.topLevel_eq`), and
`userBody` is `__InstructionExecute` (`userBody_eq`). The draws pair by `cycleDraws_spair`; the
interrupt poll returns `false` in both runs (`hpoll`, e.g. from `QuietPoll.takePending_quiet` with
no interrupt pending, claim condition `CC-TR-IRQPUBLIC`) and pairs by `takePending_spair_instr`;
the reset check by `resetCheck_spair`; the instruction step is a premise (`hbody`, e.g.
`instructionExecute_spair_stepFetched`). The top handler: a taken exception returns at once (end
label `S`, so `S.Le S'`), any other error is rethrown; the SError entry is a premise (`hserr`, to
be discharged by no SError on the cycle).

`stepPair_instrCycle`: a pairing of `__TopLevel` pairs `InstrCycle` steps; `stepPair_userCycle`
adds the SEE reset (`seeReset`, the same constant in both runs). With `runG_pair` this pairs whole
runs of `UserCycle`. Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (SPairAt.tryCatch)
set_option autoImplicit false

private theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (x y : m α) (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

/-- The user body of the top-level split is the instruction step. -/
theorem userBody_eq (real : Type) [SailReal real] :
    (userBody (real := real) : SailM Unit) = __InstructionExecute (real := real) () := by
  simp only [__InstructionExecute, userBody, userPrefix, userFetchAddr, userMid, userEnd,
    bind_assoc, pure_bind, ite_bind']
  rfl

/-- Sequencing after a step whose two results are known. -/
theorem SPairAt.bind_ok {er : Event → Event} {ε α β γ : Type} {Se M S' : SLab}
    {V : α → α → Prop} {W : β → γ → Prop} {m : EStateM ε State α}
    {f : α → EStateM ε State β} {f' : α → EStateM ε State γ} {s s' u u' : State} {a b : α}
    (hm : SPairAt er Se M V m m s s') (h₁ : m s = .ok a u) (h₂ : m s' = .ok b u')
    (hf : SLow M u u' → SPairAt er Se S' W (f a) (f' b) u u') :
    SPairAt er Se S' W (m >>= f) (m >>= f') s s' := by
  unfold SPairAt at hm ⊢
  show SResRel er Se S' W s s' (EStateM.bind m f s) (EStateM.bind m f' s')
  rw [h₁, h₂] at hm
  simp only [EStateM.bind, h₁, h₂]
  exact SResRel.prefix hm.2.1 (hf hm.2.2)

/-- The top handler from `SLow S` states: a taken exception returns (`S.Le S'`), another error is
rethrown, and the SError entry pairs by premise. -/
theorem topHandler_spair {er : Event → Event} {S S' : SLab} (hle : S.Le S')
    (hserr : ∀ i, SPairM er S S S' Eq (topHandler (.Error_SError i))
      (topHandler (.Error_SError i)))
    (e : exception) {u u' : State} (h : SLow S u u') :
    SPairAt er S S' Eq (topHandler e) (topHandler e) u u' := by
  cases e with
  | Error_SError i => exact hserr i u u' h
  | Error_ExceptionTaken _ => exact SPairAt.pure rfl (hle _ _ h)
  | _ => exact ⟨rfl, SameObs.nil rfl rfl, h⟩

/-- **B1b.** `__TopLevel` pairs from `S` to `S'`. -/
theorem topLevel_spair [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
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
    (hserr : ∀ i, SPairM er S S S' Eq (topHandler (.Error_SError i))
      (topHandler (.Error_SError i))) :
    SPairM er S S S' Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ()) := by
  intro s s' hs
  unfold SPairAt
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s (hoff s hs.2.1),
    IsaWitness.Export.S3V2Surge.topLevel_eq real s' (hoff s' hs.2.2)]
  refine SPairAt.bind (cycleDraws_spair s s' hs) ?_
  intro req req' t t' hr ht
  subst hr
  unfold interruptCatch
  refine SPairAt.tryCatch (SLab.Le.refl S) ?_
    (fun e u u' h => topHandler_spair hle hserr e h)
  obtain ⟨u, hu⟩ := hpoll req t ht.2.1
  obtain ⟨u', hu'⟩ := hpoll req t' ht.2.2
  refine SPairAt.bind_ok (takePending_spair_instr huser htme (hchoice req) ht hu hu') hu hu' ?_
  intro hl
  simp only [Bool.not_false, ↓reduceIte]
  refine SPairAt.bind (resetCheck_spair hbtt u u' hl) ?_
  intro _ _ v v' _ hv
  rw [userBody_eq]
  exact hbody v v' hv

/-- **B1b.** A pairing of `__TopLevel` pairs `InstrCycle` steps. -/
theorem stepPair_instrCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S Se S' : SLab}
    (h : SPairM er S Se S' Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ())) :
    StepPair er (InstrCycle real inv) S S' := by
  intro s s' t t' hs ht ht'
  have p := h s s' hs
  unfold SPairAt at p
  rw [ht.1, ht'.1] at p
  exact ⟨p.2.1, p.2.2⟩

/-- **B1c.** The user step: the SEE reset, then an `InstrCycle` step. -/
theorem stepPair_userCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S S₀ S' : SLab}
    (hsee : ∀ s s', SLow S s s' → SLow S₀ (seeReset s) (seeReset s'))
    (h : StepPair er (InstrCycle real inv) S₀ S') :
    StepPair er (UserCycle real inv) S S' := by
  intro s s' t t' hs ht ht'
  obtain ⟨ho, hl⟩ := h _ _ t t' (hsee s s' hs) ht ht'
  exact ⟨(SameObs.nil (s := s) (s' := s') (t := seeReset s) (t' := seeReset s') rfl rfl).trans ho,
    hl⟩

end CertiFFI.Card.Rules.Release.TwoRun
