/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VL
public import CertiFFI.Card.Rules.Release.TwoRun.StepUpgrade

/-!
# `Release.TwoRun.CT0VE`: the CT0 chain with a separate error label and a single-run upgrade

For a card whose per-step labels are not one label throughout:
* `topLevel_spair_nsRE`: `topLevel_spair_nsR` with the error label `Se` apart from the start label
  `S` (`Se.Le S'` for the handler). A start label may carry a fetch-only fact (`FetchReady`) that
  an error state need not keep.
* `ct0V_chain_RE`: `ct0V_chain_RL` with, per index `i`, the instruction step from `L₀ i` with
  error label `Le i` to a body end label `Lb i` on `L (i + 1)`'s low part (`hlab`); the end
  scope `(L (i + 1)).sinv` comes from one run (`hup`, `StepPair.upgrade`).
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun (hpoll_of_quiet topHandler_spair_ns userBody_eq)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run pollLocs)
set_option autoImplicit false

/-- **B4**, `topLevel_spair_nsR` with a separate error label `Se`. -/
theorem topLevel_spair_nsRE [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    {real : Type} [SailReal real] {er : Event → Event} {S Se S' : SLab} (hle : Se.Le S')
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (htme : ∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false)
    (hpoll : ∀ req s, S.sinv s → ∃ t, TakePendingInterrupts req s = .ok false t)
    (hchoice : ∀ req, TpiChoicePair S req)
    (hbtt : ∀ s, S.sinv s → BttNotReset s.regs)
    (hbody : SPairM er S Se S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()))
    (hnsR : ∀ s, S.sinv s → ∀ (req : InterruptReq) (s0 u : State),
      cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false u →
      ∀ (i : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
        .error (.User (.Error_SError i)) r) :
    SPairM er S Se S' Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ()) := by
  intro s s' hs
  unfold SPairAt
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s (hoff s hs.2.1),
    IsaWitness.Export.S3V2Surge.topLevel_eq real s' (hoff s' hs.2.2)]
  have hd := cycleDraws_run s
  have hd' := cycleDraws_run s'
  refine IsaWitness.Release.TwoRun.SPairAt.bind_ok (cycleDraws_spair s s' hs) hd hd' ?_
  intro ht
  have hreq : cycleReq s.choiceState = cycleReq s'.choiceState := by
    rw [hs.1.choice]
  obtain ⟨u, hu⟩ := hpoll (cycleReq s.choiceState) s ht.2.1
  obtain ⟨u', hu'⟩ := hpoll (cycleReq s.choiceState) s' ht.2.2
  have hp := takePending_spair_instr (er := er) (Se := Se) huser htme
    (hchoice (cycleReq s.choiceState)) ht hu hu'
  have hsu : S.sinv u := by
    have q := hp
    unfold SPairAt at q
    rw [hu, hu'] at q
    exact q.2.2.2.1
  rw [← hreq]
  unfold interruptCatch
  refine IsaWitness.Release.TwoRun.SPairAt.tryCatch_ns (SLab.Le.refl Se) ?_ ?_
    (fun e u u' he h => topHandler_spair_ns hle e he h)
  · refine IsaWitness.Release.TwoRun.SPairAt.bind_ok hp hu hu' ?_
    intro hl
    simp only [Bool.not_false, ↓reduceIte]
    refine SPairAt.bind (resetCheck_spair hbtt u u' hl) ?_
    intro _ _ v v' _ hv
    rw [userBody_eq]
    exact hbody v v' hv
  · intro i r hr
    simp only [bind, EStateM.bind, hu, Bool.not_false, ↓reduceIte] at hr
    exact hnsR s hs.2.1 _ s u hd hu i r hr


/-- **CT0 chain, indexed**, per index `i`: the SEE reset `L i → L₀ i` (`hsee`), the instruction
step `L₀ i → Lb i` with error label `Le i` (`hbody`), `Lb i` on `L (i + 1)`'s low part (`hlab`),
and `(L (i + 1)).sinv` after one run's cycle from `(L i).sinv` (`hup`). -/
theorem ct0V_chain_RE [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {L L₀ Le Lb : Nat → SLab} {N : Nat} (hle : ∀ i, i < N → (Le i).Le (Lb i))
    (hlab : ∀ i, i < N → (Lb i).lab = (L (i + 1)).lab)
    (hup : ∀ i, i < N → ∀ s t, (L i).sinv s → UserCycle real inv s t → (L (i + 1)).sinv t)
    (hoff : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.Off s)
    (hq : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ i, i < N → ∀ s, (L₀ i).sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ i, i < N → ∀ s, (L₀ i).sinv s → BttNotReset s.regs)
    (hagreeP : ∀ i, i < N → ∀ s s' : State, SLow (L₀ i) s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ i, i < N → ∀ s t : State, (L₀ i).sinv s → t.regs = s.regs → t.mem = s.mem →
      (L₀ i).sinv t)
    (hrest : ∀ i, i < N → ∀ s t, (L₀ i).sinv s →
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t → CycleRest real inv s t)
    (hsee : ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s'))
    (hnsR : ∀ i, i < N → ∀ s, (L₀ i).sinv s → ∀ (req : InterruptReq) (s0 u : State),
      cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false u →
      ∀ (b : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
        .error (.User (.Error_SError b)) r)
    (hbody : ∀ i, i < N → SPairM er (L₀ i) (Le i) (Lb i) Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0ClaimV real inv er L N := by
  have htop : ∀ i, i < N → SPairM er (L₀ i) (Le i) (Lb i) Eq
      (__TopLevel (real := real) () : SailM Unit) (__TopLevel (real := real) ()) := by
    intro i hi
    have huser : ∀ s, (L₀ i).sinv s → Debug.UserCtx s := fun s h => (hq i hi s h).1
    exact topLevel_spair_nsRE (er := er) (hle i hi) (hoff i hi) huser (htme i hi)
      (hpoll_of_quiet (hq i hi))
      (fun _ => tpiChoicePair_discharged huser (htme i hi) (hagreeP i hi) (hsinvT i hi))
      (hbtt i hi) (hbody i hi) (hnsR i hi)
  have hlock : LockstepV real inv L N := by
    refine lockstepV_intro fun i hi s s' t hs ht => ?_
    unfold UserCycle InstrCycle at ht ⊢
    have h0 := hsee i hi s s' hs
    have p := htop i hi _ _ h0
    unfold SPairAt at p
    rw [ht.1] at p
    cases h' : (__TopLevel (real := real) () : SailM Unit) (seeReset s') with
    | ok a t' =>
      cases a
      obtain ⟨r1, r2, r3⟩ := hrest i hi _ t' h0.2.2 h'
      exact ⟨t', rfl, r1, r2, r3⟩
    | error e t' =>
      rw [h'] at p
      exact p.elim
  refine ct0V_of_stepPairs hlock ?_
  intro i hi
  have h1 := stepPair_userCycle (inv := inv) (hsee i hi) (stepPair_instrCycle (htop i hi))
  have h2 := StepPair.upgrade h1 (hup i hi)
  have e : (⟨(Lb i).lab, (L (i + 1)).sinv⟩ : SLab) = L (i + 1) := by rw [hlab i hi]
  exact e ▸ h2

end CertiFFI.Card.Rules.Release.TwoRun
