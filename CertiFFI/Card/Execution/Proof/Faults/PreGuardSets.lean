/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Faults.ErrorOrderAuto
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorCallsDefs

open IsaWitness.Release.Export.Proof.Faults (prog_errorQuiet_sets)
@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `PreGuardSets` — `ExecInvP` + `ErrorCalls` + `ErrorOrder` bridge -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- Combine `ErrorCalls`, `ErrorOrder`, and `ProgSetsSatI` over `ExecInvP W r` to obtain
`RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E (p.run s)`. -/
theorem prog_preGuard_errorOrder {E : State → Prop} {W : Footprint} {r : State}
    {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop}
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ loc ∈ Exception.Iesb.entryReadLocs ++ Effects.errorOrderUserLocs,
        ∀ l ∈ fp, LocAlg.overlap loc l = false) →
      (∀ s, fp.Frames (g s)) → ∀ s, ExecInvP W r s → ExecInvP W r {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      ExecInvP W r s → ExecInvP W r t)
    (hCalls : ErrorCalls @Q E W cs r @PartTakenTerm)
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvP W r s →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E
        (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hO : ErrorOrder p) (hW : ProgSetsSatI P p) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) (hFr : p.FramesOK) (G : Regs → Prop) (hA : p.CallArgs @Q G) :
    ∀ s, ExecInvP W r s → G s.regs →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E (p.run s) :=
  prog_errorOrder_sets hSetS hSameS
    (ErrorCalls.nonterm_of_errorCalls hCalls)
    (ErrorCalls.term_of_errorCalls hCalls)
    hRaise p hO hW hC hR hCh hFr G hA

/-- Combine `ErrorCalls`, `ErrorQuiet` (`ProfileOrder`), and `ProgSetsSatI` over `ExecInvP W r`. -/
theorem prog_preGuard_errorQuiet {E : State → Prop} {W : Footprint} {r : State}
    {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop}
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ loc ∈ Exception.Iesb.entryReadLocs ++ Effects.errorOrderUserLocs,
        ∀ l ∈ fp, LocAlg.overlap loc l = false) →
      (∀ s, fp.Frames (g s)) → ∀ s, ExecInvP W r s → ExecInvP W r {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      ExecInvP W r s → ExecInvP W r t)
    (hCalls : ErrorCalls @Q E W cs r @PartTakenTerm)
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvP W r s →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E
        (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : Effects.Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ Effects.errorOrderUserLocs)
      @PartTakenTerm p) (hW : ProgSetsSatI P p)
    (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe) (hFr : p.FramesOK)
    (G : Regs → Prop) (hA : p.CallArgs @Q G) :
    ∀ s, ExecInvP W r s → G s.regs →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E (p.run s) :=
  prog_errorQuiet_sets hSetS hSameS
    (ErrorCalls.nonterm_of_errorCalls hCalls)
    (ErrorCalls.term_of_errorCalls hCalls)
    hRaise p hQ hW hC hR hCh hFr G hA

end CertiFFI.Card.Execution.Proof.Faults
