/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.TransferLoops
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultArg simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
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
open IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Forms

def Prefix (ts : List (Fin 32)) (p : Prog) : Prop :=
  ∀ {W : Footprint} {x : State}, DataMemoryBacked x → Mem.Store.MemPremises x →
    W.Pairwise Exception.Disj → ErrorCalls @DirectQ W (.takeException :: simpleKinds) x
      @PartTakenTerm → ProgSetsSat (CensusSet W) p → p.FramesOK → p.DrawsSafe →
    ∀ G, p.CallArgs @ErrorCallQ G → ∀ s, G s.regs → ExecInvP W x s →
      ∀ e u, p.run s = .error (.User e) u →
        (if IsExceptionTaken e then TakenRegs x u else projRegs u = projRegs x) ∨
        Traced ts false (projRegs x) (.User e) u p s

namespace Prefix
variable {ts : List (Fin 32)}

theorem same {W : Footprint} {x s t : State} (hi : ExecInvP W x s)
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) : ExecInvP W x t :=
  ⟨execInvW_of_sameRegs_takenInv' hi.1 hr (takenInv_congr' hm ht hi.1.1.1.2.2.2.2.2),
    by rw [hr]; exact hi.2⟩

theorem loop {p : Prog} (h : Transfer ts false p) : Prefix ts p := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  right
  rw [← projRegs_of_execInvP hi]
  exact h back mem hd sets frames safe G args s hg hi.1 _ u err

theorem closed (ts : List (Fin 32)) : ControlClosed (Prefix ts) where
  test ha hb := by
    intro W x back mem hd calls sets frames safe G args s hg hi e u err
    cases sets with | test sa sb =>
      cases frames with | test fa fb =>
        rw [run_test_l2] at err
        split at err
        · rename_i h
          apply Or.imp_right (Traced.lift (ReadPath.yes h))
          exact ha back mem hd calls sa fa safe.1 _ args.1 s ⟨hg,s,rfl,h⟩ hi e u err
        · rename_i h
          apply Or.imp_right (Traced.lift (ReadPath.no h))
          exact hb back mem hd calls sb fb safe.2 _ args.2 s ⟨hg,s,rfl,by simpa using h⟩ hi e u err
  bump {site p} h := by
    intro W x back mem hd calls sets frames safe G args s hg hi e u err
    cases sets with | bump sk =>
      cases frames with | bump fr =>
        apply Or.imp_right (Traced.lift ReadPath.bump)
        exact h back mem hd calls sk fr safe G args (bumpState site s) hg
          (same hi rfl rfl rfl) e u err

theorem choice {α : Type} {site : Nat} {d : Undef α} {k : α → Prog}
    (h : ∀ a, Prefix ts (k a)) : Prefix ts (.choose site d k) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases sets with | choose sk =>
    cases frames with | choose fr =>
      obtain ⟨v,hv⟩ := undef_pure_l2 d safe.1 (nextLabel site s) (bumpState site s)
      rw [run_choose_l2] at err
      simp only [EStateM.bind, hv] at err
      apply Or.imp_right (Traced.lift (ReadPath.choice hv))
      exact h v back mem hd calls (sk v) (fr v) (safe.2 v) G (args v) (bumpState site s) hg
        (same hi rfl rfl rfl) e u err

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Prefix ts (k v)) :
    Prefix ts (.peek f k) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases sets with | peek sk =>
    cases frames with | peek fr =>
      apply Or.imp_right (Traced.lift ReadPath.peek)
      exact h _ back mem hd calls (sk _) (fr _) (safe _) _ (args _) s ⟨hg,rfl⟩ hi e u err

private theorem skipState_preserves (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧
      (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem skip {ks : Regs → List Nat} {p : Prog} (h : Prefix ts p) :
    Prefix ts (.skip ks p) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases sets with | skip sk =>
    cases frames with | skip fr =>
      rw [run_skip_l2] at err
      obtain ⟨hr,hm,ht⟩ := skipState_preserves (ks s.regs) s
      apply Or.imp_right (Traced.lift ReadPath.skip)
      exact h back mem hd calls sk fr safe G args _ (by rw [hr]; exact hg)
        (same hi hr hm ht) e u err

theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (kind : ∀ s, (c s).kind ∈ .takeException :: simpleKinds)
    (nt : ∀ s, ¬ PartTakenTerm (c s)) (fa : ∀ s, FaultArg s (c s))
    (h : ∀ v, Prefix ts (k v)) : Prefix ts (.call c k) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases sets with | call sk =>
    cases frames with | call fr =>
      have res := (calls (c s) s (kind s) hi ⟨args.1 s hg,fa s⟩).1 (nt s)
      change EStateM.bind (c s).run (fun v => (k v).run) s = _ at err
      cases hc : (c s).run s with
      | ok v t =>
        rw [hc] at res
        simp only [EStateM.bind,hc] at err
        apply Or.imp_right (Traced.lift (ReadPath.call (kind s) hc))
        exact h v back mem hd calls (sk v) (fr v) (safe v) _ (args.2 v) t
          ⟨s,t,hg,hc,rfl⟩ res e u err
      | error z t =>
        rw [hc] at res
        simp only [EStateM.bind,hc] at err
        cases err
        exact .inl res.2

end Prefix
end CertiFFI.Card.Execution.Memory.Lanes
