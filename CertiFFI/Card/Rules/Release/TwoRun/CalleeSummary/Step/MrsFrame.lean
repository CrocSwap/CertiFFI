/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsArm
public import IsaWitness.Release.Export.SvebLdpAgree
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.KeyedSys
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs
import IsaWitness.Release.Export.UserSveReached
/-! Exact frame at the end of a TPIDR_EL0 cycle. The system call kind covers
writes as well as reads, so the proof uses the decoded instruction's effect directly. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs rebuildLocs_end rebuildLocs_reach)
open IsaWitness.Release.Export.SvebM1b (agree_writeX64 eretTop hti_of_s3)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp seeSet_restore)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.System.Missing11 IsaWitness.Release.KeyedSys
open IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open ArmFull.Functions IsaWitness.Std.Regime

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
  (agree_trans agree_of_restore)

private theorem no_gpr : ∀ l ∈ rebuildLocs, ∀ i, (Loc.gpr i).overlaps l = false := by
  decide +kernel

theorem mrsTpidr_frame {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Mrs.form)
    (rt : BitVec 5) (hx : Mrs.encode (tpidrFields rt) = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Mrs.form.seeIndex s0.regs → btiFault s' = false)
    (hFgt : FgtTpidrOff s.regs)
    {t : State} (hc : InstrCycle real inv s t)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hreg : rt.toNat < 31) (hw : w.extractLsb' 12 20 ≠ eretTop)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    Agree rebuildLocs s.regs t.regs ∧ t.regs.PSTATE.BTYPE = Register.BTypeNext.get s.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have ew := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, reach⟩ := hexec
    obtain ⟨u, ok, -, eq⟩ := mrsTpidr_exec I hI hS4 H w hcf rt hx hbti hFgt reach hform
    have e : (cs.prog real d.fields).run sExec = .ok () sMid := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [ok] at h; cases h
    have last := hend sX sExec sMid d cs hform ⟨sF, drawn, reach⟩ e
    rw [ok] at e
    cases e
    constructor
    · have a1 := InstrFrame.reachExec_agree rebuildLocs_reach hS4 (reachFetchHyp H) reach
      apply agree_comp a1
      intro l hl
      have a2 : Agree [l] sX.regs (Register.SEE.set Mrs.form.seeIndex sX.regs) :=
        agree_of_restore (seeSet_restore _ _) (fun y hy => by
          rw [List.mem_singleton] at hy
          subst hy
          exact IsaWitness.Release.Export.S3Rebuild.see_rebuildLocs l hl)
      have a3 : Agree [l] (Register.SEE.set Mrs.form.seeIndex sX.regs) sMid.regs := by
        rw [eq]
        have h := agree_writeX64 (no_gpr l hl) rt (Register.TPIDR_EL0.get sX.regs)
          (Register.SEE.set Mrs.form.seeIndex sX.regs)
        unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 at h
        split at h
        · omega
        · exact h
      exact agree_trans a2 (agree_trans a3 (last l (rebuildLocs_end l hl))) l (by simp)
    · have a1 : Agree [.field .BTypeNext] s.regs sX.regs :=
        InstrFrame.reachExec_agree (by decide) hS4 (reachFetchHyp H) reach
      have bn := congrArg (fun q : Regs => Register.BTypeNext.get q)
        (a1 _ (List.mem_singleton.mpr rfl))
      simp [Loc.copy, Register.BTypeNext] at bn
      have ti : Register.__ThisInstr.get sMid.regs = w := by
        rw [eq]
        exact hti_of_s3 hS4 H w sF sX drawn reach
      rw [hendp.btypeUpdate (by rw [ti]; exact hw), eq]
      exact bn.symm

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
