/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Defs.ErrorCalls
public import CertiFFI.Card.Execution.Defs.TakenRegs
public import IsaWitness.Cycle.Export.UserFormGap
public import CertiFFI.Card.Execution.Proof.Faults.ErrorQuietSets
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.WriteV2Base

/-! # User L2 (M9) Lift primitive error projections through the census program. -/

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

open CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Effects
namespace CertiFFI.Card.Execution.Proof.Effects
set_option autoImplicit false

private theorem exec_to_end {s : State} (entry : CycleExecReady s) : CycleEpilogueReady s := by
  have h := entry.1
  have cfg := entry.2
  refine ⟨h.off.speIdle, fun _ => ?_⟩
  refine ⟨cfg.1, cfg.2.1, cfg.2.2, h.user.noAArch32Above, h.user.aa64el0, ?_, h.off.mdscr.1⟩
  rw [h.user.el0]
  exact fun h => absurd h (by decide)

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hRCM : RestoreComposeMono.Facts] [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]

theorem set_census {W : Footprint} {r : State} (hd : W.Pairwise Exception.Disj)
    (g : State → Regs → Regs) (fp : Footprint) (set : CensusSet W g fp)
    (dis : ∀ k ∈ Exception.Iesb.entryReadLocs ++ errorOrderUserLocs, ∀ l ∈ fp,
      LocAlg.overlap k l = false)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (hi : ExecInvP W r s) :
    ExecInvP W r {s with regs := g s s.regs} := by
  have entry := fun k hk => dis k (List.mem_append_left _ hk)
  have hw : ExecW r {s with regs := g s s.regs} :=
    leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
      (Q := fun _ _ => True) (Term := fun _ => False) r W hd
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (.setRegs g fp .done) (.inl ⟨entry, trivial⟩)
      (ProgSetsSatI.setRegs set .done) (.setRegs .done) (.setRegs .done)
      trivial (.setRegs fr .done) trivial s hi.1
  refine ⟨⟨⟨hw, fun k hk => LocAlg.agreeAt_trans (hi.1.1.2 k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr s) (entry k hk) s.regs))⟩,
    hRCM.restore_trans hd _ _ _ hi.1.2 (hRCM.restore_frame_mono set.1 (fr s s.regs))⟩, ?_⟩
  exact fun k hk => LocAlg.agreeAt_trans (hi.2 k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr s)
      (dis k (List.mem_append_right _ hk)) s.regs))

theorem faultRun [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {Q : ∀ {α : Type}, State → Call α → Prop} {term : ∀ {α : Type}, Call α → Prop}
    {W : Footprint} {r s : State} {p : Prog} {ks : List CallKind}
    (hd : W.Pairwise Exception.Disj) (init : ExecInvP W r s)
    (hq : Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @term p)
    (sets : ProgSetsSat (CensusSet W) p) (calls : p.Calls ks)
    (allowed : p.Raises [.undefined, .see, .exceptionTaken, .unpredictable])
    (safe : p.DrawsSafe) (frames : p.FramesOK) (args : p.CallArgs @Q (fun _ => True))
    (ok : ErrorCalls @Q W ks r @term) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) (p.run s) := by
  refine prog_errorQuiet_sets (Is := ExecInvP W r) (P := CensusSet W)
    (Term := @term) (Q := @Q) (set_census hd) ?_
    (fun a v hk hi ha => (ok a v hk hi ha).1)
    (fun a v hk hi ha => (ok a v hk hi ha).2) ?_
    p hq sets calls allowed safe frames _ args s init trivial
  · intro a b hr hm ht hi
    exact ⟨execInvW_of_sameRegs_takenInv' hi.1 hr (takenInv_congr' hm ht hi.1.1.1.2.2.2.2.2),
      by rw [hr]; exact hi.2⟩
  · intro e v hk hi
    have ha : AllowedExc e := by
      cases e <;> simp [RaiseKind.of] at hk <;>
        simp [AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]
    refine ⟨ha, ?_⟩
    split
    · exact fun _ => ⟨exec_to_end hi.1.1.1.1, projRegs_of_execInvP hi⟩
    · exact projRegs_of_execInvP hi

end CertiFFI.Card.Execution.Proof.Effects
