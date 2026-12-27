/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUB
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.StoreF
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.UFrame
/-!
# `Walk.Site.Store`: single stores with their frames (D2309 C1)

`storeStepB`: `LineCert.storeUStepB` (any base) with the user registers kept (`UserKeptV1`) and
the EL0 byte view: given the read-descriptor separation and the write's no-alias fact at
`seeReset s`, and the configuration kept to `t`, every low byte outside the write reads as at
`seeReset s`, and the written bytes read back the stored data.
-/
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
namespace CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- `baseVal` reads only the user view. -/
theorem baseVal_proj {a b : State} (h : projRegs a = projRegs b) (Rn : BitVec 5) :
    IsaWitness.Release.Export.KitLdpPost.baseVal Rn a.regs = IsaWitness.Release.Export.KitLdpPost.baseVal Rn b.regs := by
  unfold IsaWitness.Release.Export.KitLdpPost.baseVal
  split
  · exact congrArg UserRegs.sp h
  · unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [gpr_of_projRegs h]

section Store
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
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

/-- **The single-store step with its frames** at index `k`, any base. -/
theorem storeStepB (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hsl : ∀ u, Site k u → siteStoreUB (words k) see dsz Rn off u) (s t : State)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hna : WriteNoAlias (seeReset s) (storeVAB Rn off s.regs)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr ∧
      SvebM1b.UserKeptV1 s.regs t.regs ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false →
        ¬ InFoot (storeVAB Rn off s.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) q →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
      ∀ j < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
        Translate.el0ReadByte? t (storeVAB Rn off s.regs + BitVec.ofNat 64 j) =
          some ((Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)
            (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)).extractLsb' (8 * j) 8) := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, hpc, hg⟩ :=
    KitStore.storeU_gprB I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc x hx
      dsz Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (hsl _ hsite) hend
  have hu := storeU_userV1_KB I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc
    x hx dsz Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (hsl _ hsite) hend
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, mst, ⟨hPW, -⟩, hmm, -, he, -⟩ :=
    storeU_memBF I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf D hdata hcf E see ks hc x hx
      dsz Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite)
      InstrFrame.endFp hend
  have hva : storeVAB Rn off st.regs = storeVAB Rn off s.regs := by
    show IsaWitness.Release.Export.KitLdpPost.baseVal Rn st.regs + off = IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs + off
    rw [est, KitLdpPost.baseVal_see, baseVal_proj hp]
    rfl
  have hdat : IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs =
      IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs := by
    apply storeData_congr
    rw [est, see_gpr, gpr_of_projRegs hp]
    rfl
  rw [hva, hdat] at hPW
  obtain ⟨fr, rb⟩ := bytes_of_store hCL hS4 H reach sep est mst hPW hna
    (he.memPreserved.trans hmm) hcfg
  exact ⟨hpc, hg, hu, fr, rb⟩

/-- **The STP pre-index step with its byte view** at index `k`, any base: `LineCert.stpPreStep`'s
registers, and the 16-byte write of `Xt`, `Xt2` at `base + imm` in the EL0 view. -/
theorem stpPreStepF (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.Fields)
    (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.encode x = words k)
    (hsf : x.sf = 1#1) (hov : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpPre (words k) x u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hna : WriteNoAlias (seeReset s) (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat ≠ 31 then s.regs.gpr.setIfInBounds x.Rn.toNat
          (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x)
        else s.regs.gpr) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
          IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x
        else s.regs.SP_EL0) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false →
        ¬ InFoot (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
      ∀ j < IsaWitness.Forms.Impl.LdstKit.pbytes2 64,
        Translate.el0ReadByte? t (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x + BitVec.ofNat 64 j) =
          some ((KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
            (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)).extractLsb' (8 * j) 8) := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, hpc, hg, hsp⟩ :=
    KitStp.stpPre_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite) hend
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, mst, ⟨hPW, -⟩, hmm, -, he, -⟩ :=
    stpPre_memF I hI hCL hS4 hP hClean hDraws H hcyc (words k) hf hcf x hx hsf hov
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
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x =
      IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x := by
    rw [est, KitLdpPost.baseVal_see, baseVal_proj hp]
    rfl
  rw [hva, KitStp.stpData_le _ _ _ hbe, storeData_congr 64 x.Rt hgg,
    storeData_congr 64 x.Rt2 hgg] at hPW
  obtain ⟨fr, rb⟩ := bytes_of_store hCL hS4 H reach sep est mst hPW hna
    (he.memPreserved.trans hmm) hcfg
  exact ⟨hpc, hg, hsp, fr, rb⟩

end Store
end CertiFFI.Card.Walk.Site
