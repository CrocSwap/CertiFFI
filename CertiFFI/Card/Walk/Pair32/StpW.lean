/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Pair32.StpWCondition
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Walk.Site.StpOffF
public import CertiFFI.Card.Rules.Release.Export.KitStpW
/-!
# `Walk.Pair32.StpW`: 32-bit STP (signed offset) with its frames (I3b)

`siteStpOffW`, `stpOffWStepF` and `stpOffWKeep`: `Step.stpOffStepF`/`stpOffKeep` for the 32-bit
pair (`stp Wt, Wt2`, `KitStp.stpOffW_gpr`, `KitStp.stpOffW_mem`): no writeback, GPRs and `SP_EL0`
kept, every low byte outside the 8 written reads as at `seeReset s`, the written bytes read back
`stpLEW` of the pair.
-/
open IsaWitness.Release.Export.KitStore (storeData_congr)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans gpr_of_projRegs kit_hend_of see_gpr userKept_of_endAgree)
open IsaWitness.Release.Export.Walk.Site (baseVal_proj)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export.KitStore
namespace CertiFFI.Card.Walk.Pair32
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

open IsaWitness.Std.Mem.Store IsaWitness.Forms.Impl

section StpOffW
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

/-- **The STP offset step with its byte view** at index `k`, any base: `LineCert.stpPreStep`'s
registers, and the 8-byte write of `Wt`, `Wt2` at `base + imm` in the EL0 view. -/
theorem stpOffWStepF (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 0#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOffW (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hna : WriteNoAlias (seeReset s) (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 32))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false →
        ¬ InFoot (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) q →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
      ∀ j < IsaWitness.Forms.Impl.LdstKit.pbytes2 32,
        Translate.el0ReadByte? t (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x + BitVec.ofNat 64 j) =
          some ((IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 x.Rt s.regs)
            (IsaWitness.Forms.Impl.LdstKit.storeData 32 x.Rt2 s.regs)).extractLsb' (8 * j) 8) := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffW_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite) hend
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, mst, hPW, hmm, -, he, -⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffW_mem I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false := by
    rw [est]; exact (hsl _ hsite sExec ⟨sF, drawn, reach⟩).2.2.2.1
  have hgg : st.regs.gpr = s.regs.gpr := by
    rw [est, see_gpr, gpr_of_projRegs hp]; rfl
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x =
      IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x := by
    rw [est, IsaWitness.Release.Export.KitLdpPost.baseVal_see, baseVal_proj hp]
    rfl
  rw [hva, IsaWitness.Release.Export.KitStp.stpDataW_le _ _ _ hbe, storeData_congr 32 x.Rt hgg,
    storeData_congr 32 x.Rt2 hgg] at hPW
  obtain ⟨fr, rb⟩ := bytes_of_store hCL hS4 H reach sep est mst hPW hna
    (he.memPreserved.trans hmm) hcfg
  exact ⟨hpc, hg, hsp, fr, rb⟩

/-- **STP offset keeps `V0`-`V31` and `ExtraKept`.** -/
theorem stpOffWKeep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 0#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOffW (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      ExtraKept s.regs t.regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, -, hPW, -, hsm, -, ha⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffW_mem I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := (reach_regs hS4 H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU hX
  have hk := stpRegs_keep x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) t1.regs
  refine ⟨fun i => ?_, ?_⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, hPW.1, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex _) ?_
    rw [← est, ← hPW.1]
    exact extraKept_trans hk.2 hX



theorem stpOffWFlags (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 0#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOffW (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, -, hPW, -, hsm, -, ha⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffW_mem I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := (reach_regs hS4 H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU
  have hps : (IsaWitness.Release.Export.KitStp.stpRegs x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
        IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) t1.regs).PSTATE = s.regs.PSTATE := by
    have hsr : ∀ r : Regs, (IsaWitness.Release.Export.KitStp.stpRegs x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) + IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) r).PSTATE = r.PSTATE := fun r => by unfold IsaWitness.Release.Export.KitStp.stpRegs IsaWitness.Forms.Impl.LdstKit.speGPR; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    rw [hsr, hPW.1, est]; exact hPx
  exact ⟨hU.2.2.1.trans (congrArg _ hps), hU.2.2.2.1.trans (congrArg _ hps),
    hU.2.2.2.2.1.trans (congrArg _ hps), hU.2.2.2.2.2.1.trans (congrArg _ hps)⟩


theorem stpOffWHalfStepF (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 0#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOffWHalf (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hna : WriteNoAlias (seeReset s) (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 32))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false →
        ¬ InFoot (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) q →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
      ∀ j < IsaWitness.Forms.Impl.LdstKit.pbytes2 32,
        Translate.el0ReadByte? t (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x + BitVec.ofNat 64 j) =
          some ((IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 x.Rt s.regs)
            (IsaWitness.Forms.Impl.LdstKit.storeData 32 x.Rt2 s.regs)).extractLsb' (8 * j) 8) := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffWHalf_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite) hend
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, mst, hPW, hmm, -, he, -⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffWHalf_mem I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false := by
    rw [est]; exact (hsl _ hsite sExec ⟨sF, drawn, reach⟩).2.2.2.1
  have hgg : st.regs.gpr = s.regs.gpr := by
    rw [est, see_gpr, gpr_of_projRegs hp]; rfl
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x =
      IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
        IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x := by
    rw [est, IsaWitness.Release.Export.KitLdpPost.baseVal_see, baseVal_proj hp]
    rfl
  rw [hva, IsaWitness.Release.Export.KitStp.stpDataW_le _ _ _ hbe, storeData_congr 32 x.Rt hgg,
    storeData_congr 32 x.Rt2 hgg] at hPW
  obtain ⟨fr, rb⟩ := bytes_of_store hCL hS4 H reach sep est mst hPW hna
    (he.memPreserved.trans hmm) hcfg
  exact ⟨hpc, hg, hsp, fr, rb⟩

/-- **STP offset keeps `V0`-`V31` and `ExtraKept`.** -/
theorem stpOffWHalfKeep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 0#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOffWHalf (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      ExtraKept s.regs t.regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, -, hPW, -, hsm, -, ha⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffWHalf_mem I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := (reach_regs hS4 H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU hX
  have hk := stpRegs_keep x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) t1.regs
  refine ⟨fun i => ?_, ?_⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, hPW.1, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex _) ?_
    rw [← est, ← hPW.1]
    exact extraKept_trans hk.2 hX



theorem stpOffWHalfFlags (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 0#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOffWHalf (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, -, hPW, -, hsm, -, ha⟩ :=
    IsaWitness.Release.Export.KitStp.stpOffWHalf_mem I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a, b, c, -, d⟩ := hsl _ hsite s0 h
        exact ⟨a, b, c, d⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := (reach_regs hS4 H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU
  have hps : (IsaWitness.Release.Export.KitStp.stpRegs x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
        IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) t1.regs).PSTATE = s.regs.PSTATE := by
    have hsr : ∀ r : Regs, (IsaWitness.Release.Export.KitStp.stpRegs x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) + IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) r).PSTATE = r.PSTATE := fun r => by unfold IsaWitness.Release.Export.KitStp.stpRegs IsaWitness.Forms.Impl.LdstKit.speGPR; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    rw [hsr, hPW.1, est]; exact hPx
  exact ⟨hU.2.2.1.trans (congrArg _ hps), hU.2.2.2.1.trans (congrArg _ hps),
    hU.2.2.2.2.1.trans (congrArg _ hps), hU.2.2.2.2.2.1.trans (congrArg _ hps)⟩

end StpOffW
end CertiFFI.Card.Walk.Pair32
