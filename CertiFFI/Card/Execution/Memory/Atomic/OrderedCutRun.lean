/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Atomic.OrderedCutRunDefs
public import CertiFFI.Card.Execution.Cycle.Export.Routes
public import IsaWitness.Release.Export.Memory.Atomic.OrderedCutFold

open IsaWitness.Std.Leak (CallReplays imageByte replayWrites replayWrites_append)
@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

private theorem skip_image (ks : List Nat) (s : State) :
    imageByte (skipState ks s) = imageByte s := by
  induction ks generalizing s with
  | nil => rfl
  | cons site ks ih => exact ih (bumpState site s)

/-- Under the per-kind flat interpretation, the full flat execution replays
the write log, with the last occurrence winning even at repeated addresses. -/
theorem CallReplays.run {H : Handler} {W : WriteFnR} {cs : List CallKind}
    (calls : CallReplays H W cs) {p : Prog} (hc : p.Calls cs) (hd : p.DrawsSafe)
    {s t : State} (hr : Prog.runWith H p s = .ok () t) (q : BitVec 64) :
    imageByte t q = replayWrites (imageByte s) (writeLogR H W p s) q := by
  induction p generalizing s with
  | done =>
    rw [Prog.runWith] at hr
    cases hr
    rfl
  | raise => rw [Prog.runWith] at hr; contradiction
  | setRegs _ _ k ih | bump _ k ih =>
    cases hc
    rw [Prog.runWith] at hr
    rw [writeLogR]
    exact ih (by assumption) hd hr
  | skip ks k ih =>
    cases hc
    rw [Prog.runWith] at hr
    rw [writeLogR, ← skip_image (ks s.regs) s]
    exact ih (by assumption) hd hr
  | peek g k ih =>
    cases hc with
    | peek hk =>
      rw [Prog.runWith] at hr
      rw [writeLogR]
      exact ih _ (hk _) (hd _) hr
  | test c a b ia ib =>
    cases hc with
    | test ha hb =>
      rw [Prog.runWith] at hr
      rw [writeLogR]
      rw [Prog.DrawsSafe] at hd
      by_cases he : c s = true <;> simp only [he, ↓reduceIte] at hr ⊢
      · exact ia ha hd.1 hr
      · exact ib hb hd.2 hr
  | choose site u k ih =>
    cases hc with
    | choose hk =>
      rw [Prog.DrawsSafe] at hd
      obtain ⟨v, hv⟩ := IsaWitness.Cycle.Proof.User.Effects.undef_pure_l2 u hd.1
        (nextLabel site s) (bumpState site s)
      simp only [Prog.runWith, writeLogR, hv] at hr ⊢
      exact ih v (hk v) (hd.2 v) hr
  | call c k ih =>
    cases hc with
    | call hn hk =>
      rw [Prog.runWith] at hr
      rw [writeLogR]
      cases he : H (c s) s with
      | error => rw [he] at hr; contradiction
      | ok v g =>
        rw [he] at hr
        simp only [replayWrites_append]
        rw [← show imageByte g = replayWrites (imageByte s) (W s.regs (c s) v) from
          funext (calls _ (hn s) _ _ _ he)]
        exact ih v (hk v) (hd v) hr

end CertiFFI.Card.Execution.Std.Leak
