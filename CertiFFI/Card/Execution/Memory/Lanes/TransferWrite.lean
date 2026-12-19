/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.Transfer
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Forms
namespace Transfer
variable {ts : List (Fin 32)} {b : Bool}

theorem closed (ts : List (Fin 32)) (b : Bool) : ControlClosed (Transfer ts b) where
  test ha hb := by
    intro W x back mem hd sets frames safe G args s hg hi e u err
    cases sets with | test sa sb =>
      cases frames with | test fa fb =>
        rw [run_test_l2] at err
        split at err
        · rename_i h
          apply Traced.lift (ReadPath.yes h)
          exact ha back mem hd sa fa safe.1 _ args.1 s ⟨hg,s,rfl,h⟩ hi e u err
        · rename_i h
          apply Traced.lift (ReadPath.no h)
          exact hb back mem hd sb fb safe.2 _ args.2 s ⟨hg,s,rfl,by simpa using h⟩ hi e u err
  bump {site p} h := by
    intro W x back mem hd sets frames safe G args s hg hi e u err
    cases sets with | bump sk =>
      cases frames with | bump fr =>
        apply Traced.lift ReadPath.bump
        exact h back mem hd sk fr safe G args (bumpState site s) hg
          (execInvW_of_sameRegs_takenInv' hi rfl hi.1.1.2.2.2.2.2) e u err

theorem choice {α : Type} {site : Nat} {d : Undef α} {k : α → Prog}
    (h : ∀ a, Transfer ts b (k a)) : Transfer ts b (.choose site d k) := by
  intro W x back mem hd sets frames safe G args s hg hi e u err
  cases sets with | choose sk =>
    cases frames with | choose fr =>
      obtain ⟨v,hv⟩ := undef_pure_l2 d safe.1 (nextLabel site s) (bumpState site s)
      rw [run_choose_l2] at err
      simp only [EStateM.bind, hv] at err
      apply Traced.lift (ReadPath.choice hv)
      exact h v back mem hd (sk v) (fr v) (safe.2 v) G (args v) (bumpState site s) hg
        (execInvW_of_sameRegs_takenInv' hi rfl hi.1.1.2.2.2.2.2) e u err

theorem write (i : Fin 32) (v : State → Regs → BitVec 2048) {k : Prog}
    (h : Transfer ts false k) : Transfer (i :: ts) true
      (.setRegs (fun s r => Impl.SimdReg.updateZ i (v s r) r) [.z i] k) := by
  intro W x back mem hd sets frames safe G args s hg hi e u err
  cases sets with | setRegs sub sk =>
    cases frames with | setRegs fr fk =>
      let g := fun s r => Impl.SimdReg.updateZ i (v s r) r
      let z := { s with regs := g s s.regs }
      have dis : ∀ r ∈ Iesb.entryReadLocs, ∀ l ∈ [Loc.z i], LocAlg.overlap r l = false := by
        suffices ∀ j : Fin 32, ∀ r ∈ Iesb.entryReadLocs,
            ∀ l ∈ [Loc.z j], LocAlg.overlap r l = false from this i
        unfold Iesb.entryReadLocs
        decide +kernel
      have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
      have hw : ExecW x z :=
        leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
          (Q := fun _ _ => True) (Term := fun _ => False) x W hd
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (.setRegs g [.z i] .done) (.inl ⟨dis, trivial⟩)
          (ProgSetsSatI.setRegs sub .done) (.setRegs .done) (.setRegs .done)
          trivial (.setRegs fr .done) trivial s hi
      have mono :
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts :=
        inferInstance
      have hz : ExecInvW W x z :=
        ⟨⟨hw, fun l hl => LocAlg.agreeAt_trans (hi.1.2 l hl)
          (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr s) (dis l hl) s.regs))⟩,
          mono.restore_trans hd _ _ _ hi.2 (mono.restore_frame_mono sub.1 (fr s s.regs))⟩
      obtain ⟨⟨he, fault, ec, _⟩,ok,path,_⟩ :=
        h back mem hd sk fk safe _ args z ⟨s,hg,rfl⟩ hz e u err
      exact ⟨⟨he, fault.prepend (LaneAgree.of_updateZ s i _), ec, by simp⟩,
        ok,.write path,by simp⟩

private theorem through (ts : List (Fin 32)) (k : Prog) :
    ControlClosed (fun p => Transfer ts true (Impl.Prog.thenProg p k)) where
  test ha hb := (closed _ _).test ha hb
  bump h := (closed _ _).bump h

theorem writeThen {n : Nat} (i : Fin 32) (v : Regs → BitVec n) {k : Prog}
    (h : Transfer ts false k) :
    Transfer (i :: ts) true (Impl.Prog.thenProg (Impl.SimdReg.writeV i v) k) := by
  apply (through _ k).test
  · apply lengthSetup (through _ k) true
    apply askEnabled (through _ k)
    intro _
    exact choice fun _ => write i _ h
  · apply lengthSetup (through _ k) false
    apply askEnabled (through _ k)
    intro _
    exact choice fun _ => write i _ h

end Transfer
end CertiFFI.Card.Execution.Memory.Lanes
