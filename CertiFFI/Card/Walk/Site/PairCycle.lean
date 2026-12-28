/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Val
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.PairKeep
/-!
# `Walk.Site.PairCycle`: the SP-writing pair steps keep the vector/extra
    frame (D2309)

`stpPreStepF` and `ldpPostStepR` write `SP_EL0`, so they do not state `UserKeptV1`. These two
siblings give the rest of the frame: `V0`-`V31` (low 128 bits) and `ExtraKept`, from the kit step
(`stpPre_memF`, `KitLdpPost.ldpPost_step`), `PairKeep` and the end-of-instruction agreement.
-/
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans kit_hend_of plannedRead_run userKept_of_endAgree)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export.KitStore
namespace CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem postState (d e n : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : ArmFull.Regs) :
    (IsaWitness.Release.Export.KitLdpPost.postRegs d e n a v r).PSTATE = r.PSTATE := by
  have wx (d : BitVec 5) (y : BitVec 64) (q : ArmFull.Regs) :
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).PSTATE = q.PSTATE :=
    (IsaWitness.Release.Export.KitL1.writeX64_kept d y q).1
  unfold IsaWitness.Release.Export.KitLdpPost.postRegs
  dsimp only
  have finish (q : ArmFull.Regs) :
      (if ArmFull.Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q).PSTATE =
        q.PSTATE := by split <;> rfl
  rw [finish]
  split <;> simp only [wx]

section Pair
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws


/-- **STP pre-index keeps `V0`-`V31` and `ExtraKept`.** -/
theorem stpPreKeep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.encode x = words k)
    (hsf : x.sf = 1#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpPre (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      ExtraKept s.regs t.regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, -, ⟨hPW, -⟩, -, hsm, -, ha⟩ :=
    stpPre_memF I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := (reach_regs hS4 H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU hX
  have hk := stpRegs_keep x.Rn true (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x) t1.regs
  refine ⟨fun i => ?_, ?_⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, hPW.1, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.form.seeIndex _) ?_
    rw [← est, ← hPW.1]
    exact extraKept_trans hk.2 hX

/-- **LDP post-index keeps `V0`-`V31` and `ExtraKept`.** -/
theorem ldpPostKeep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.Fields)
    (lo hi : State → BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.encode x = words k)
    (hsf : x.sf = 1#1) (hwb : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.ovLDP x = false)
    (hsl : ∀ u, Site k u → siteLdpPost (words k) x (lo u) (hi u) u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      ExtraKept s.regs t.regs ∧
      t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    IsaWitness.Release.Export.KitLdpPost.ldpPost_step I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hwb hne
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = (seeReset s).regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, -, -, hc⟩ := hsl _ hsite s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := by rw [est] at hPs; exact hPs
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  have hk := postRegs_keep x.Rt x.Rt2 x.Rn (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.form.seeIndex sExec.regs) +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset x) v t1.regs
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, hPr, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.form.seeIndex _) ?_
    rw [← est, ← hPr]
    exact extraKept_trans hk.2 hX
  · refine ⟨hU.2.2.1.trans ?_, hU.2.2.2.1.trans ?_, hU.2.2.2.2.1.trans ?_, hU.2.2.2.2.2.1.trans ?_⟩
    all_goals rw [postState, hPr, hPs] <;> rfl

end Pair
end CertiFFI.Card.Walk.Site
