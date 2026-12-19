/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Faults.S3ProjQuietRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Cycle.Export.FaultRun

/-! A taken call sees the initial user projection before any overlapping write. -/

@[expose] public noncomputable section

open IsaWitness.Cycle.Proof.User.Faults
open Sail ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open CertiFFI.Card.Execution.Proof.Faults
namespace CertiFFI.Card.Execution.Release.Export.Entry
set_option autoImplicit false

theorem prewrite_trap_frame {P : (State → Regs → Regs) → Footprint → Prop}
    {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (sX : State) (W : Footprint)
    (hSetInv : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) →
      (∀ s, fp.Frames (g s)) → ∀ s, ExecInvW W sX s → ExecInvW W sX {s with regs := g s s.regs})
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, ExecW sX s → ExecW sX {s with regs := g s s.regs})
    (hSameInv : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      t.events = s.events → ExecInvW W sX s → ExecInvW W sX t)
    (hSameW : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      t.events = s.events → ExecW sX s → ExecW sX t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP W sX s →
      Q s c → ¬ Term c →
      RunOK2 (ExecInvP W sX) (ExecW sX) (fun t => projRegs t = projRegs s) ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP W sX s →
      Q s c → Term c →
      RunOK2 (ExecW sX) (ExecW sX) (fun t => projRegs t = projRegs s) ((c.run : SailM α) s))
    (hRaise : ∀ e : exception, RaiseKind.of e ∈ rks → AllowedExc e)
    (p : Prog) (hQ : p.ViewQuietTS (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) Term)
    (hW : ProgSetsSat P p) (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe)
    (hF : p.FramesOK) (hA : p.CallArgs Q (fun _ => True))
    {s t : State} (init : ExecInvP W sX s)
    (trap : p.run s = .error (.User (.Error_ExceptionTaken ())) t) :
    projRegs t = projRegs sX := by
  have result := prog_runOK_projQuiet (E := fun u => projRegs u = projRegs sX)
    sX W hSetInv hSetW hSameInv hSameW
    (fun c u hk hi eq ha hn => by
      have localRun := hCall c u hk hi ha hn
      simp only [eq] at localRun
      exact localRun)
    (fun c u hk hi eq ha ht => by
      have localRun := hCallT c u hk hi ha ht
      simp only [eq] at localRun
      exact localRun)
    (fun e u hk hi eq => by
      refine ⟨hRaise e hk, ?_⟩
      split
      · exact eq
      · exact hi.1.1.1)
    p hQ hW hC hR hCh hF hA s init
  rw [trap] at result
  exact result.2

end CertiFFI.Card.Execution.Release.Export.Entry
