/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.RunOK
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection

/-! # User Lane L5B (`M3`): `S3ProjQuietRun` — generic `PreGuard` run (D1124) -/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Cycle.Proof.User.Effects

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

private theorem agree_of_disjointP {ls fp : List Loc} {g : Regs → Regs}
    (fr : Footprint.Frames fp g)
    (hd : ∀ k ∈ ls, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) (r : Regs) :
    Agree ls r (g r) :=
  fun k hk => UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged fr (hd k hk) r)

/-- Generic `PreGuard` run over `ViewQuietTS` and `ProgSetsSat`. -/
theorem prog_runOK_projQuiet {E : State → Prop} {P : (State → Regs → Regs) → Footprint → Prop}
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
      projRegs s = projRegs sX → Q s c → ¬ Term c →
      RunOK2 (ExecInvP W sX) (ExecW sX) E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP W sX s →
      projRegs s = projRegs sX → Q s c → Term c →
      RunOK2 (ExecW sX) (ExecW sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvP W sX s →
      projRegs s = projRegs sX →
      RunOK2 (ExecInvP W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuietTS (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) Term)
    (hW : ProgSetsSat P p) (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe)
    (hF : p.FramesOK) (hA : p.CallArgs Q (fun _ => True)) :
    ∀ s, ExecInvP W sX s → RunOK (ExecW sX) E (p.run s) := fun s hs =>
  prog_runOK_quietTS_args_sets (Is := ExecInvP W sX) (Iw := ExecW sX)
    (R := Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) (P := P) (Term := Term)
    (fun _ h => h.1.1.1)
    (fun g fp hfp hd fr s hs =>
      ⟨hSetInv g fp hfp (fun r hr => hd r (List.mem_append_left _ hr)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
         (agree_of_disjointP (fr s) (fun r hr => hd r (List.mem_append_right _ hr)) s.regs k hk)⟩)
    hSetW
    (fun _ _ hr hm ht he h => ⟨hSameInv _ _ hr hm ht he h.1, by rw [hr]; exact h.2⟩)
    hSameW
    (fun c s hk hs hq hnt => hCall c s hk hs (projRegs_of_execInvP hs) hq hnt)
    (fun c s hk hs hq ht => hCallT c s hk hs (projRegs_of_execInvP hs) hq ht)
    (fun e s hk hs => hRaise e s hk hs (projRegs_of_execInvP hs))
    p hQ hW hC hR hCh hF _ hA s hs trivial

/-- Widening the read set: `ViewQuietTS` at a superset implies it at the subset. -/
theorem viewQuietTS_mono {R R' : List Loc} {Term : ∀ {α : Type}, Call α → Prop}
    (h : ∀ r ∈ R, r ∈ R') : ∀ p : Prog, p.ViewQuietTS R' Term → p.ViewQuietTS R Term := by
  intro p
  induction p with
  | done => intro _; trivial
  | setRegs _ _ _ ih =>
    intro hp
    rcases hp with ⟨hd, hk⟩ | hl
    · exact Or.inl ⟨fun r hr => hd r (h r hr), ih hk⟩
    · exact Or.inr hl
  | bump _ _ ih => exact ih
  | skip _ _ ih => exact ih
  | peek _ _ ih => exact fun hp v => ih v (hp v)
  | choose _ _ _ ih => exact fun hp v => ih v (hp v)
  | test _ _ _ iht ihe => exact fun hp => ⟨iht hp.1, ihe hp.2⟩
  | call _ _ ih =>
    intro hp
    rcases hp with ⟨hnt, hk⟩ | hl
    · exact Or.inl ⟨hnt, fun v => ih v (hk v)⟩
    · exact Or.inr hl
  | raise _ => intro _; trivial

end CertiFFI.Card.Execution.Proof.Faults
