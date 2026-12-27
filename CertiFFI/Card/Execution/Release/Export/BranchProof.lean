/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.BranchTail
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs set_census)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.Forms.Branch
open IsaWitness.Std.Cycle.Proof.S3V2

def OrderedWith (P : Footprint → State → Prop) (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x : State⦄ ⦃ks : List CallKind⦄, P W x →
    W.Pairwise Exception.Disj →
    ErrorCalls @ErrorCallQ W ks x @PartTakenTerm → p.Calls ks →
    ProgSetsSat (CensusSet W) p → p.FramesOK → ∀ G, p.CallArgs @ErrorCallQ G →
    ∀ t, ExecInvP W x t → G t.regs →
    RunOK2 (fun _ => True) (fun u => projRegs u = projRegs x) (TakenRegs x) (p.run t)

abbrev BranchOrder := OrderedWith (fun _ _ => True)

namespace BranchOrder
variable {P : Footprint → State → Prop}


theorem tail {p : Prog} (h : BranchTail p) : OrderedWith P p := by
  intro W x ks sup hd _ _ hs hf _ _ t hi _
  obtain ⟨u, ok⟩ := h hd hs hf hi.1.1.1
  rw [ok]
  trivial

theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (nt : ∀ s, ¬ PartTakenTerm (c s)) (h : ∀ v, OrderedWith P (k v)) :
    OrderedWith P (.call c k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | call hm hk => ?_
  cases hs with | call sk => ?_
  cases hf with | call fk => ?_
  change RunOK2 _ _ _ (((c t).run >>= fun v => (k v).run) t)
  exact runOK2_bind ((he _ t (hm t) hi (ha.1 t hg)).1 (nt t)) fun v u run hu =>
    h v sup hd he (hk v) (sk v) (fk v) _ (ha.2 v) u hu ⟨t, u, hg, run, rfl⟩

theorem quietWrite {g fp} {k : Prog}
    (dis : ∀ r ∈ Exception.Iesb.entryReadLocs ++ errorOrderUserLocs, ∀ l ∈ fp,
      LocAlg.overlap r l = false) (h : OrderedWith P k) : OrderedWith P (.setRegs g fp k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | setRegs hk => ?_
  cases hs with | setRegs sub sk => ?_
  cases hf with | setRegs fr fk => ?_
  exact h sup hd he hk sk fk _ ha _ (set_census hd g fp sub dis fr t hi) ⟨t, hg, rfl⟩

private theorem sameInv {W : Footprint} {x t u : State} (hi : ExecInvP W x t)
    (hr : u.regs = t.regs) (hm : u.mem = t.mem) (ht : u.tags = t.tags) : ExecInvP W x u :=
  ⟨execInvW_of_sameRegs_takenInv' hi.1 hr (takenInv_congr' hm ht hi.1.1.1.2.2.2.2.2),
    by rw [hr]; exact hi.2⟩

theorem bump {site : Nat} {k : Prog} (h : OrderedWith P k) : OrderedWith P (.bump site k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | bump hk => ?_
  cases hs with | bump sk => ?_
  cases hf with | bump fk => ?_
  exact h sup hd he hk sk fk G ha (bumpState site t) (sameInv hi rfl rfl rfl) hg

theorem skip {sites : Regs → List Nat} {k : Prog} (h : OrderedWith P k) :
    OrderedWith P (.skip sites k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | skip hk => ?_
  cases hs with | skip sk => ?_
  cases hf with | skip fk => ?_
  rw [run_skip_l2]
  generalize sites t.regs = ns
  induction ns generalizing t with
  | nil => exact h sup hd he hk sk fk G ha t hi hg
  | cons i _ ih => exact ih (bumpState i t) (sameInv hi rfl rfl rfl) hg

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, OrderedWith P (k v)) :
    OrderedWith P (.peek f k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | peek hk => ?_
  cases hs with | peek sk => ?_
  cases hf with | peek fk => ?_
  exact h (f t.regs) sup hd he (hk _) (sk _) (fk _) _ (ha _) t hi ⟨hg, rfl⟩

theorem choice {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (safe : u.Safe) (h : ∀ v, OrderedWith P (k v)) : OrderedWith P (.choose site u k) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | choose hk => ?_
  cases hs with | choose sk => ?_
  cases hf with | choose fk => ?_
  obtain ⟨v, hv⟩ := undef_pure_l2 u safe (nextLabel site t) (bumpState site t)
  rw [run_choose_l2, EStateM.bind, hv]
  exact h v sup hd he (hk v) (sk v) (fk v) G (ha v) (bumpState site t) (sameInv hi rfl rfl rfl) hg

theorem test {c : State → Bool} {a b : Prog} (yes : OrderedWith P a) (no : OrderedWith P b) :
    OrderedWith P (.test c a b) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  cases hc with | test h1 h2 => ?_
  cases hs with | test s1 s2 => ?_
  cases hf with | test f1 f2 => ?_
  rw [run_test_l2]
  split
  · exact yes sup hd he h1 s1 f1 _ ha.1 t hi ⟨hg, t, rfl, by assumption⟩
  exact no sup hd he h2 s2 f2 _ ha.2 t hi ⟨hg, t, rfl, by simpa using ‹¬c t = true›⟩

theorem fail : OrderedWith P (.raise fun _ => .Error_Undefined ()) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  exact ⟨by simp [AllowedExc, IsUNDEFINED], projRegs_of_execInvP hi⟩

theorem stop : OrderedWith P (.raise fun _ => .Error_ExceptionTaken ()) := by
  intro W x ks sup hd he hc hs hf G ha t hi hg
  exact ⟨by simp [AllowedExc, IsExceptionTaken], fun nz => (nz hi.1.1.1.1.1.user.el0).elim⟩

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : OrderedWith P p) :
    OrderedWith P (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks p) := by
  have hks : OrderedWith P (IsaWitness.Forms.Impl.BtiStep.bumps ks p) := by
    induction ks with
    | nil => exact h
    | cons _ _ ih => exact bump ih
  exact quietWrite see_disjoint_projection hks

theorem eod (b : Bool) {p : Prog} (h : OrderedWith P p) :
    OrderedWith P (IsaWitness.Forms.Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · exact test (call (fun _ h => h) fun _ => h) h

theorem eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b v, OrderedWith P (D b v)) : ∀ cs ∈ IsaWitness.Forms.Impl.EodCases.cases D see ks,
      ∀ (real : Type) [SailReal real] v, OrderedWith P (cs.prog real v) := by
  intro cs hc R _ v
  simp only [IsaWitness.Forms.Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false v)
  · exact decode see ks (h true v)


theorem cases {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ v, OrderedWith P (E.prog v)) : ∀ cs ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] v, OrderedWith P (cs.prog real v) := by
  intro cs hc R _ v
  simp only [IsaWitness.Forms.Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h v)
  · exact decode see ks (test (call (fun _ h => h) fun _ => h v) (h v))

end BranchOrder
end CertiFFI.Card.Execution.Release.Export.Faults
