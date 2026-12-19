/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleTopNS
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid

/-!
# `Release.TwoRun.CycleTopNSR`: the no-SError premise from the cycle outcome (CT0 O5)

`topLevel_spair_ns` asks `hns` at every `S.sinv` state; it is used only at the state after the
cycle's draws and poll from an `S.sinv` state (`cycleDraws` keeps the state). This module:
* `topLevel_spair_nsR`: `topLevel_spair_ns` with `hns` asked only there (`hnsR`);
* `innerNS_of_reach`: no SError on the caught block `resetCheck; userBody` after the poll, from
  the real run to `__DecodeExecute` (`ReachExec`) and its outcome (`RetireOrTaken`);
* `hnsR_of_cycleResult`: `hnsR` at `s` from `SveV1.CycleResult real inv k s w` (the card's cycle
  outcome: the poll takes an interrupt, or the selected word retires or takes an exception), with
  no chip name here (`CycleFacts gb10` supplies `CycleResult` at the card instance, D1629).
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run)
set_option autoImplicit false

/-- No SError on the caught block, at the state after the draws and the poll, from the real run
to `__DecodeExecute` and its outcome. -/
theorem innerNS_of_reach {real : Type} [SailReal real] {s f x t : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w)
    (result : SveV1.RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t)
    {req : InterruptReq} {s0 u : State} (hd : cycleDraws s = .ok req s0)
    (hp : TakePendingInterrupts req s0 = .ok false u) (i : Bool) (r : State) :
    (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
      .error (.User (.Error_SError i)) r := by
  obtain ⟨req', s0', s1, s2, draw, poll, reset, body⟩ := SveV1.reachBody (real := real) reach
  rw [hd] at draw
  cases draw
  rw [hp] at poll
  cases poll
  intro h
  simp only [bind, EStateM.bind, reset, body] at h
  rcases result with ⟨u1, v1, ok, event, done⟩ | ⟨ex, u1, err, branch⟩
  · simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
      ok, event, done] at h
    cases h
  · have restore : EStateM.Backtrackable.restore u1 (EStateM.Backtrackable.save x) = u1 := rfl
    rcases branch with ⟨taken, done⟩ | ⟨_, handler⟩
    · have eq : ex = .Error_ExceptionTaken () := by
        cases ex <;> first | rfl | contradiction
      subst ex
      simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
        err, restore, execHandler_taken, done] at h
      cases h
    · simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
        err, restore, handler] at h
      cases h

/-- `hnsR` at `s` from the card's cycle outcome `CycleResult` (no chip name). -/
theorem hnsR_of_cycleResult {real : Type} [SailReal real] {inv : SveV1.Inventory}
    {k : SveV1.DeltaKey} {s : State} {w : BitVec 32}
    (hcr : SveV1.CycleResult real inv k s w)
    {req : InterruptReq} {s0 u : State} (hd : cycleDraws s = .ok req s0)
    (hp : TakePendingInterrupts req s0 = .ok false u) (i : Bool) (r : State) :
    (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
      .error (.User (.Error_SError i)) r := by
  rcases hcr with
    ⟨final, -, -, ⟨-, req', hd', htpi⟩ | ⟨-, drawn, sF, sX, reach, -, -, result⟩⟩
  · rw [hd] at hd'
    cases hd'
    rw [hp] at htpi
    cases htpi
  · exact innerNS_of_reach reach result hd hp i r

/-- **B4**, `topLevel_spair_ns` with the no-SError premise asked only after the draws and the
poll from an `S.sinv` state (`hnsR`; `hnsR_of_cycleResult` discharges it from the cycle
outcome). -/
theorem topLevel_spair_nsR [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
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
    (hnsR : ∀ s, S.sinv s → ∀ (req : InterruptReq) (s0 u : State),
      cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false u →
      ∀ (i : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
        .error (.User (.Error_SError i)) r) :
    SPairM er S S S' Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ()) := by
  intro s s' hs
  unfold SPairAt
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s (hoff s hs.2.1),
    IsaWitness.Export.S3V2Surge.topLevel_eq real s' (hoff s' hs.2.2)]
  have hd := cycleDraws_run s
  have hd' := cycleDraws_run s'
  refine SPairAt.bind_ok (cycleDraws_spair s s' hs) hd hd' ?_
  intro ht
  have hreq : cycleReq s.choiceState = cycleReq s'.choiceState := by
    rw [hs.1.choice]
  obtain ⟨u, hu⟩ := hpoll (cycleReq s.choiceState) s ht.2.1
  obtain ⟨u', hu'⟩ := hpoll (cycleReq s.choiceState) s' ht.2.2
  have hp := takePending_spair_instr (er := er) (Se := S) huser htme
    (hchoice (cycleReq s.choiceState)) ht hu hu'
  have hsu : S.sinv u := by
    have q := hp
    unfold SPairAt at q
    rw [hu, hu'] at q
    exact q.2.2.2.1
  rw [← hreq]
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
    exact hnsR s hs.2.1 _ s u hd hu i r hr

end CertiFFI.Card.Rules.Release.TwoRun
