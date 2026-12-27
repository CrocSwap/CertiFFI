/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Release.Export.Proof.Faults.ErrorQuietSets
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorQuietWrites

/-! # User Lane L5B (`M3`): `ErrorOrderAuto` — `ErrorOrder` → `RunOK2` combinators (D1124) -/

open IsaWitness.Release.Export.Proof.Faults (prog_errorQuiet_sets)
@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Cycle.Proof.User.Effects

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- `ErrorOrder` implies `RunOK2 (fun _ => True) Iw E` over `ProgSetsSatI` without needing a
manual `Prog.ErrorQuiet` proof. -/
theorem prog_errorOrder_sets {Is Iw E : State → Prop}
    {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop}
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ r ∈ Exception.Iesb.entryReadLocs ++ errorOrderUserLocs,
        ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → ¬ PartTakenTerm c →
      RunOK2 Is Iw E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → PartTakenTerm c →
      RunOK2 (fun _ => True) Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 (fun _ => True) Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hO : ErrorOrder p) (hW : ProgSetsSatI P p) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) (hFr : p.FramesOK) (G : Regs → Prop) (hA : p.CallArgs Q G) :
    ∀ s, Is s → G s.regs → RunOK2 (fun _ => True) Iw E (p.run s) :=
  prog_errorQuiet_sets hSetS hSameS hCall hCallT hRaise p
    (Effects.ErrorOrder.quiet hO hCh) hW hC hR hCh hFr G hA

/-- Any program whose writes are disjoint from `R` and whose calls are non-terminal satisfies
`RunOK2 (fun _ => True) Iw E` over `ProgSetsSatI`. -/
theorem prog_disjoint_writes_sets {Is Iw E : State → Prop} {R ws : List Loc}
    {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (dis : ∀ r ∈ R, ∀ l ∈ ws, UserView.LocAlg.overlap r l = false)
    (nonterm : ∀ {α : Type} (c : Call α), c.kind ∈ cs → ¬ Term c)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → ¬ Term c →
      RunOK2 Is Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 (fun _ => True) Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hw : p.Writes ws) (hW : ProgSetsSatI P p) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) (hFr : p.FramesOK) (G : Regs → Prop) (hA : p.CallArgs Q G) :
    ∀ s, Is s → G s.regs → RunOK2 (fun _ => True) Iw E (p.run s) :=
  prog_errorQuiet_sets hSetS hSameS hCall
    (fun c _ hk _ _ ht => absurd ht (nonterm c hk))
    hRaise p (errorQuiet_of_writes dis nonterm hw hC) hW hC hR hCh hFr G hA

end CertiFFI.Card.Execution.Proof.Faults
