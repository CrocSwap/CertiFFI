/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CT0V
public import IsaWitness.Release.Export.TwoRunCycleTopNSR

/-!
# `Release.TwoRun.CT0VNS`: `ct0V_chain` with the no-SError premise from the cycle outcome (CT0 O5)

`ct0V_chain_R`: `ct0V_chain` (tworun, `CT0V`) with `hns` replaced by `hnsR`, asked only after the
draws and the poll from an `(L₀ i).sinv` state (`topLevel_spair_nsR`). `ct0V_chain_CR`: the same
with `hnsR` discharged from the card's cycle outcome, `(L₀ i).sinv s → CycleResult` at `s`
(`hnsR_of_cycleResult`; at the card instance from `SveV1.CycleFacts`, phasec).
-/

open IsaWitness.Release.TwoRun (hnsR_of_cycleResult hpoll_of_quiet topLevel_spair_nsR)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (pollLocs)
set_option autoImplicit false

section
variable [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
  {L L₀ : Nat → SLab} {N : Nat}

/-- **CT0 chain, indexed**, with the no-SError premise only after the draws and the poll. -/
theorem ct0V_chain_R (hle : ∀ i, i < N → (L₀ i).Le (L (i + 1)))
    (hoff : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.Off s)
    (hq : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ i, i < N → ∀ s, (L₀ i).sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ i, i < N → ∀ s, (L₀ i).sinv s → BttNotReset s.regs)
    (hagreeP : ∀ i, i < N → ∀ s s' : State, SLow (L₀ i) s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ i, i < N → ∀ s t : State, (L₀ i).sinv s → t.regs = s.regs → t.mem = s.mem →
      (L₀ i).sinv t)
    (hlock : LockstepV real inv L N)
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
  refine ct0V_of_stepPairs hlock ?_
  intro i hi
  have huser : ∀ s, (L₀ i).sinv s → Debug.UserCtx s := fun s h => (hq i hi s h).1
  have htop := topLevel_spair_nsR (er := er) (hle i hi) (hoff i hi) huser (htme i hi)
    (hpoll_of_quiet (hq i hi))
    (fun _ => tpiChoicePair_discharged huser (htme i hi) (hagreeP i hi) (hsinvT i hi))
    (hbtt i hi) (hbody i hi) (hnsR i hi)
  exact stepPair_userCycle (hsee i hi) (stepPair_instrCycle htop)

/-- `ct0V_chain_R` with the no-SError premise from the card's cycle outcome at each
`(L₀ i).sinv` state. -/
theorem ct0V_chain_CR (hle : ∀ i, i < N → (L₀ i).Le (L (i + 1)))
    (hoff : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.Off s)
    (hq : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ i, i < N → ∀ s, (L₀ i).sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ i, i < N → ∀ s, (L₀ i).sinv s → BttNotReset s.regs)
    (hagreeP : ∀ i, i < N → ∀ s s' : State, SLow (L₀ i) s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ i, i < N → ∀ s t : State, (L₀ i).sinv s → t.regs = s.regs → t.mem = s.mem →
      (L₀ i).sinv t)
    (hlock : LockstepV real inv L N)
    (hsee : ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s'))
    (hcr : ∀ i, i < N → ∀ s, (L₀ i).sinv s →
      ∃ (sinv : SveV1.Inventory) (k : SveV1.DeltaKey) (w : BitVec 32),
        SveV1.CycleResult real sinv k s w)
    (hbody : ∀ i, i < N → SPairM er (L₀ i) (L₀ i) (L (i + 1)) Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0ClaimV real inv er L N :=
  ct0V_chain_R hle hoff hq htme hbtt hagreeP hsinvT hlock hsee
    (fun i hi s hs _ _ _ hd hp b r => by
      obtain ⟨_, _, _, h⟩ := hcr i hi s hs
      exact hnsR_of_cycleResult h hd hp b r)
    hbody

end

end CertiFFI.Card.Rules.Release.TwoRun
