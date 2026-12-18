/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Selected

public section
open CertiFFI.Card.Rules.Std.SveV1.RegisterRelease
open CertiFFI.Card.Rules.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

private theorem kernelAtSee {r : Regs} (kernel : KernelMaintainedCfg r) (idx : Int) :
    KernelMaintainedCfg (Register.SEE.set idx r) := by
  refine ⟨?_, kernel.edscrNonDebug, kernel.mair, kernel.e0pd1⟩
  intro a ha
  have all : kernelMaintainedCfgAtoms.all
      (fun x => match x with | .sysInt .SEE _ => false | _ => true) = true := by decide
  have ok := List.all_eq_true.mp all a ha
  have held := kernel.atoms a ha
  cases a with
  | sysInt b n =>
    have ne : b ≠ .SEE := by intro h; subst b; simp at ok
    change (Atom.sysInt b n).holds { r with bank_Int := RegMap.set r.bank_Int .SEE idx } = true
    simpa [Atom.holds, RegMap.set, ne] using held
  | _ => exact held

structure HandlerExit (s : State) (idx : Int) (ex : exception) (z : State) : Prop where
  frame : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true →
    CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs
  undefined : IsExceptionTaken ex ≠ true →
    ex = .Error_Undefined () ∧ z.regs = Register.SEE.set idx s.regs
  elevated : IsExceptionTaken ex = true → z.regs.PSTATE.EL ≠ EL0

theorem handlerExit {s z : State} {idx : Int} {ex : exception}
    {result : EStateM.Result (Sail.Error exception) State Unit}
    (post : TerminalExit s idx result) (inv : ExecInvW [] s s)
    (ran : result = .error (.User ex) z) : HandlerExit s idx ex z := by
  cases post with
  | normal _ h _ => rw [h] at ran; cases ran
  | undef _ h same =>
    rw [h] at ran
    cases ran
    refine ⟨fun _ => ?_, fun _ => ⟨rfl, same⟩, ?_⟩
    · rw [same]
      exact ⟨inv.1.1.2.1.1, kernelAtSee inv.1.1.2.2.1 idx⟩
    · intro bad; cases bad
  | taken _ h _ upper =>
    rw [h] at ran
    cases ran
    exact ⟨(fun bad => by cases bad), fun nt => (nt rfl).elim, fun _ => upper⟩

theorem cntbHandler {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {ex : exception} (sel : select w floor = some (.extra .cntb))
    (ready : Ready .cntb s) (matched : MatchesChipFull gb10 s.regs) (inv : ExecInvW [] s s)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z) :
    HandlerExit s DeltaKey.cntb.desc.see ex z :=
  handlerExit (cntbSelectedRelease (real := real) sel ready inv.1.1.1
    inv.1.1.2.1.2 matched).terminal inv ran

theorem dupHandler {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {ex : exception} (sel : select w floor = some (.extra .dup))
    (ready : Ready .dup s) (matched : MatchesChipFull gb10 s.regs) (inv : ExecInvW [] s s)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z) :
    HandlerExit s DeltaKey.dup.desc.see ex z :=
  handlerExit (dupSelectedRelease (real := real) sel ready inv.1.1.1
    inv.1.1.2.1.2 matched).terminal inv ran

theorem ptrueHandler {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {ex : exception} (sel : select w floor = some (.extra .ptrue))
    (ready : Ready .ptrue s) (matched : MatchesChipFull gb10 s.regs) (inv : ExecInvW [] s s)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z) :
    HandlerExit s DeltaKey.ptrue.desc.see ex z :=
  handlerExit (ptrueSelectedRelease (real := real) sel ready inv.1.1.1
    inv.1.1.2.1.2 matched).terminal inv ran

theorem whileloHandler {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} {ex : exception} (sel : select w floor = some (.extra .whilelo))
    (ready : Ready .whilelo s) (matched : MatchesChipFull gb10 s.regs) (inv : ExecInvW [] s s)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z) :
    HandlerExit s DeltaKey.whilelo.desc.see ex z :=
  handlerExit (whileloSelectedRelease (real := real) sel ready inv.1.1.1
    inv.1.1.2.1.2 matched).terminal inv ran

end CertiFFI.Card.Rules.Std.SveV1
