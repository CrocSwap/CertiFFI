/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScalarSetup

open IsaWitness.Release.TwoRun.ScalarIndex (Op word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore


attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
open CertiFFI.Card.Entry OSWitness.Machine
open CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun.ScalarIndex hiding Op word

variable {E : Env} {P : BitVec 64 → Prop} {p : RunStep} {c : Context}
  {align : Nat}

open CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg SvebM1b
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std.Translate (el0ReadByte?)
open IsaWitness.Forms.Impl

def pairCheck (d : Nat) : Listing.Op → Bool
  | .ldp x => memCheck (LdpOffset.encode x) && decide (
      classifyForm (LdpOffset.encode x) = some LdpOffset.form ∧ LdpOffset.ovLDP x = false ∧
      ((x.sf = 0#1 ∧ d = 8) ∨ (x.sf = 1#1 ∧ x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31)))
  | .stp x => memCheck (StpOffset.encode x) && decide (
      classifyForm (StpOffset.encode x) = some StpOffset.form ∧ StpOffset.ovST x = false ∧
      ((x.sf = 0#1 ∧ d = 4) ∨ (x.sf = 1#1 ∧ d = 8)))
  | .stpPost x => memCheck (StpPost.encode x) && decide (
      classifyForm (StpPost.encode x) = some StpPost.form ∧ d = 8 ∧
      x.sf = 1#1 ∧ StpPost.ovST x = false ∧ x.Rn.toNat ≠ 31)
  | _ => false

def pairExtra (d : Nat) (s : State) : Listing.Op → Prop
  | .ldp x => (x.sf = 1#1 → d ≠ 8 → LdpExact.NormalEvents) ∧
      (x.sf = 0#1 → (OpStep.baseOf s.regs.gpr s.regs.SP_EL0 x.Rn + LdpOffset.offset x).toNat
        + 16 ≤ 2^55)
  | .stp x => x.sf = 0#1 → IsaWitness.Release.TwoRun.StpWord.LaneEvents 8 4
  | _ => True

private theorem advance {op : Listing.Op} {r0 : Regs} (h : Retired E P p op align)
    (m : memCheck op.encode = true) (cyc : UserCycle Rat fullInventory p.pre p.post)
    (init : Setup r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) (ag : Agree g4Locs (seeReset p.pre).regs p.post.regs) :
    Setup r0 (seeReset p.post) := by
  have av := memAvoidOfCheck m (w := op.encode) rfl
  exact init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

theorem pairStep {op : Listing.Op} (point : Point) (ok : pairCheck align op = true)
    (h : Retired E P p op align) (priv : StorePrivate c P p.pre op)
    (extra : pairExtra align p.pre op)
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point op).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  unfold pairCheck at ok
  split at ok
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,ov,md⟩ := ok
    rcases md with ⟨sf,rfl⟩|⟨sf,rt,rt2⟩
    · exact ⟨retiredLdpW h sf ov (extra.2 sf),
        advance h m cyc init zero (CT0AccessFrame.narrowAgree h sf ov cf cyc)⟩
    have grant : align = 8 ∨ LdpExact.NormalEvents := by
      by_cases ha : align = 8
      · exact .inl ha
      exact .inr (extra.1 sf ha)
    exact ⟨retiredLdp h sf ov grant,setupLdp h sf ov cf rt rt2 (memAvoidOfCheck m rfl) cyc init zero⟩
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,ov,md⟩ := ok
    rcases md with ⟨sf,rfl⟩|⟨sf,rfl⟩
    · refine ⟨retiredStpW h ⟨sf,ov⟩ (extra sf) priv,advance h m cyc init zero ?_⟩
      let y := IsaWitness.Release.TwoRun.PairIndex.offset x
      have len : IsaWitness.Release.TwoRun.PairIndex.len y = 8 := by
        simp only [IsaWitness.Release.TwoRun.PairIndex.len,y,IsaWitness.Release.TwoRun.PairIndex.offset,StpOffset.dsz,sf]
        decide +kernel
      refine CT0AccessFrame.storePairAgree (E := E) (P := P) (op := .stp x) y ?_ ?_ rfl rfl
        (IsaWitness.Release.TwoRun.PairIndex.offsetShape x ov) (by intro he; cases he) (.inl len) cf cyc
      · rw [len]; exact h
      rw [len]
      simp only [CertiFFI.Card.Entry.shape,accessAt,y,IsaWitness.Release.TwoRun.PairIndex.offset,StpOffset.dsz,sf]
      rfl
    exact retiredStp point h priv sf ov cf (memAvoidOfCheck m rfl) cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,rfl,cond⟩ := ok
    refine ⟨retiredStpPostView h cond priv,advance h m cyc init zero ?_⟩
    let y := IsaWitness.Release.TwoRun.PairIndex.post x
    have len : IsaWitness.Release.TwoRun.PairIndex.len y = 16 := by
      simp only [IsaWitness.Release.TwoRun.PairIndex.len,y,IsaWitness.Release.TwoRun.PairIndex.post,StpPost.dsz,cond.1,↓reduceIte]
      decide +kernel
    refine CT0AccessFrame.storePairAgree (E := E) (P := P) (op := .stpPost x) y ?_ ?_ rfl rfl
      (IsaWitness.Release.TwoRun.PairIndex.postShape x cond.2.1) (fun _ => cond.2.2) (.inr len) cf cyc
    · rw [len]; exact h
    rw [len]
    simp only [CertiFFI.Card.Entry.shape,accessAt,y,IsaWitness.Release.TwoRun.PairIndex.post,StpPost.dsz,cond.1,↓reduceIte]
    rfl
  · cases ok

/-- A common check for all steps. The recorded alignment is immaterial
on rows that never access data memory. -/
def recordedCheck (d : Nat) (op : Listing.Op) : Bool :=
  scalarCheck d op || pairCheck d op ||
    (pilotCheck op && (match CertiFFI.Card.Entry.shape op with
      | .noData => true
      | _ => d == pilotAlign op))

def ExtraAt (d : Nat) (s : State) (op : Listing.Op) : Prop :=
  scalarEvents d op ∧ pairExtra d s op

theorem recordedStep {op : Listing.Op} (point : Point) (ok : recordedCheck align op = true)
    (h : Retired E P p op align) (priv : StorePrivate c P p.pre op)
    (extra : ExtraAt align p.pre op)
    (branch : ∀ x, op = .condBranch x → Fixed point p.pre)
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point op).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  simp only [recordedCheck,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with (ok|ok)|⟨ok,md⟩
  · exact scalarStep point ok h priv extra.1 cyc init zero
  · exact pairStep point ok h priv extra.2 cyc init zero
  refine pilotStep point ok ?_ priv branch cyc init zero
  split at md
  · rename_i e
    refine ⟨h.code,h.cursor,h.plain,h.nr,?_⟩
    rw [e]
    trivial
  rw [← beq_iff_eq.mp md]
  exact h

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
