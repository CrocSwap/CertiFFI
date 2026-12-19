/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Faults.PreGuardSets
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.CensusFaultDefs

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `ProfileCensusCore` — form-level `ProfileCensus` theorem (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- Execute any case of a `ProfileFaultForm` under `ExecInvP W r`, yielding `RunOK2`. -/
theorem profileCensus_case {f : Form} {w : FormWitness f} {E : State → Prop}
    {W : Footprint} {r : State} {P : (State → Regs → Regs) → Footprint → Prop}
    {rks : List RaiseKind} {Q : ∀ {α : Type}, State → Call α → Prop}
    (hProf : ProfileFaultForm w)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ loc ∈ Exception.Iesb.entryReadLocs ++ Effects.errorOrderUserLocs,
        ∀ l ∈ fp, LocAlg.overlap loc l = false) →
      (∀ s, fp.Frames (g s)) → ∀ s, ExecInvP W r s → ExecInvP W r {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      ExecInvP W r s → ExecInvP W r t)
    (hCalls : ErrorCalls @Q E W w.effects.calls r @PartTakenTerm)
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvP W r s →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E
        (.error (.User e) s : EStateM.Result _ State Unit))
    {cs : Case w.spec.Fields} (hcs : cs ∈ w.spec.cases)
    (real : Type) [SailReal real] (x : w.spec.Fields)
    (hW : ProgSetsSatI P (cs.prog real x))
    (hC : (cs.prog real x).Calls w.effects.calls)
    (hR : (cs.prog real x).Raises rks)
    (hCh : (cs.prog real x).DrawsSafe)
    (hFr : (cs.prog real x).FramesOK)
    (G : Regs → Prop) (hA : (cs.prog real x).CallArgs @Q G)
    (s : State) (hi : ExecInvP W r s) (hg : G s.regs) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E ((cs.prog real x).run s) :=
  prog_preGuard_errorQuiet hSetS hSameS hCalls hRaise (cs.prog real x)
    (hProf.2.2 cs hcs real x) hW hC hR hCh hFr G hA s hi hg

end CertiFFI.Card.Execution.Proof.Faults
