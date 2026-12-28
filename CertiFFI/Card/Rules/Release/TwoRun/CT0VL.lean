/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VLDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VNS

/-!
# `Release.TwoRun.CT0VL`: per-index lockstep from the cycle pairing (CT0 O4a)

`LockstepV` (B4-LOCK) asks the second run to take a user cycle whenever the first does. The
cycle pairing already gives that the second run's `__TopLevel` returns normally when the first
does (`SPairAt` relates an `ok` only to an `ok`), so what is left is single-run: the second run's
cycle is an `.instr` outcome, takes no exception and stays at EL0 (`hrest`, the card's S3
classification at an `L₀ i` state).
* `lockstepV_of_top`: `LockstepV` from the per-index `__TopLevel` pairing, the SEE-reset step
  `hsee` and `hrest`.
* `ct0V_chain_RL`: `ct0V_chain_R` with `hlock` replaced by `hrest`.
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun (hpoll_of_quiet topLevel_spair_nsR)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (pollLocs)
set_option autoImplicit false

/-- **B4-LOCK** from the per-index cycle pairing and the single-run rest of the cycle. -/
theorem lockstepV_of_top {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L L₀ : Nat → SLab} {Se : Nat → SLab} {N : Nat}
    (hsee : ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s'))
    (htop : ∀ i, i < N → SPairM er (L₀ i) (Se i) (L (i + 1)) Eq
      (__TopLevel (real := real) () : SailM Unit) (__TopLevel (real := real) ()))
    (hrest : ∀ i, i < N → ∀ s t, (L₀ i).sinv s →
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t → CycleRest real inv s t) :
    LockstepV real inv L N := by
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

/-- **CT0 chain, indexed**, with no lockstep premise: `ct0V_chain_R` with `hlock` replaced by
the single-run rest of each cycle from an `L₀ i` state (`hrest`). -/
theorem ct0V_chain_RL [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {L L₀ : Nat → SLab} {N : Nat} (hle : ∀ i, i < N → (L₀ i).Le (L (i + 1)))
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
    (hbody : ∀ i, i < N → SPairM er (L₀ i) (L₀ i) (L (i + 1)) Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0ClaimV real inv er L N := by
  have htop : ∀ i, i < N → SPairM er (L₀ i) (L₀ i) (L (i + 1)) Eq
      (__TopLevel (real := real) () : SailM Unit) (__TopLevel (real := real) ()) := by
    intro i hi
    have huser : ∀ s, (L₀ i).sinv s → Debug.UserCtx s := fun s h => (hq i hi s h).1
    exact topLevel_spair_nsR (er := er) (hle i hi) (hoff i hi) huser (htme i hi)
      (hpoll_of_quiet (hq i hi))
      (fun _ => tpiChoicePair_discharged huser (htme i hi) (hagreeP i hi) (hsinvT i hi))
      (hbtt i hi) (hbody i hi) (hnsR i hi)
  refine ct0V_of_stepPairs (lockstepV_of_top hsee htop hrest) ?_
  intro i hi
  exact stepPair_userCycle (hsee i hi) (stepPair_instrCycle (htop i hi))

end CertiFFI.Card.Rules.Release.TwoRun
