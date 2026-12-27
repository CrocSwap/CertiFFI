/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstU
public import CertiFFI.Card.Rules.Release.Export.KitLoadR
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.InterruptView
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUB
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.UFrame
/-!
# `Walk.Site.Load`: single loads with the read frame (D2309 C1)

`loadStepR`: `LineCert.loadUStep` with `KitLoad.loadU_gprR`'s low-half EL0 read frame: given the
read-descriptor separation at `seeReset s` and the configuration kept to `t`, every low VA reads
the same byte at `t` as at `seeReset s`.
-/
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp site_view)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- `seeReset` keeps the EL0 byte view. -/
theorem el0ReadByte_seeReset [IsaWitness.ModelIface.Step.StepFacts] (t : State) (va : BitVec 64) :
    Translate.el0ReadByte? (seeReset t) va = Translate.el0ReadByte? t va := by
  unfold Translate.el0ReadByte?
  rw [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

theorem baseVal_rd64 {Rn : BitVec 5} (hRn : Rn.toNat ≠ 31) (r : Regs) :
    IsaWitness.Release.Export.KitLdpPost.baseVal Rn r = IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r := by
  unfold IsaWitness.Release.Export.KitLdpPost.baseVal
  split
  · exact absurd ‹_› hRn
  · rfl

section Load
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

/-- **The single-load step with the read frame** at index `k`. -/
theorem loadStepR (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → siteLoadU (words k) see dsz Rn off u)
    (hbind : ∀ u, Site k u → loadBinds (words k) see dsz regsz sg Rn off (val u) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat (val (seeReset s)) ∧
      SvebM1b.UserKeptV1 s.regs t.regs ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg, hb⟩ :=
    KitLoad.loadU_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc x hx
      dsz regsz sg Rn Rt off hE hRn hRt IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (val (seeReset s)) (fun s0 h => ⟨(hsl _ hsite s0 h).1, hbind _ hsite s0 h,
          (hsl _ hsite s0 h).2⟩) hend
      sep hcfg
  have hu := KitLoad.loadU_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see
    ks hc x hx dsz regsz sg Rn Rt off hE hRn
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite) hend
  exact ⟨hpc, hg, hu, hb⟩

/-- **The LDP (signed offset) step with its frames** at index `k`, base not `SP`: `Rt := lo`,
`Rt2 := hi` (values of the site state), the user registers kept, the read frame. -/
theorem ldpStepR (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (lo hi : State → BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
        (hRn : x.Rn.toNat ≠ 31)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdpB (words k) x (lo u) (hi u) u)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds
        x.Rt2.toNat (hi (seeReset s)) ∧
      SvebM1b.UserKeptV1 s.regs t.regs ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  have hs := hsl _ hsite
  have htc : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.tc x = true := by simp
      [IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.tc, hRn]
  obtain ⟨_, _, _, _, _, hpc, hg, hb⟩ :=
    SvebM1b.ldp_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hne hRn
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 (lo (seeReset s))
      (hi (seeReset s))
      (fun s0 h => by
        obtain ⟨a, -, c, d, e, f⟩ := hs s0 h
        refine ⟨a, c, d, fun st t1 v e1 m1 p1 => ?_, fun st D e1 m1 => ?_⟩
        · rw [← baseVal_rd64 hRn] at p1; exact e st t1 v e1 m1 p1
        · have := f st D e1 m1; rw [baseVal_rd64 hRn, htc] at this; exact this)
      hend sep hcfg
  have hu := ldp_userV1B I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hne
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => by
      obtain ⟨a, b, c, -, -, f⟩ := hs s0 h
      exact ⟨a, b, c, f⟩) hend
  exact ⟨hpc, hg, hu, hb⟩

/-- **The LDP post-index step with its read frame** at index `k`, any base. -/
theorem ldpPostStepR (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.Fields)
    (lo hi : State → BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.form)
    (hx : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.encode x = words k)
    (hsf : x.sf = 1#1) (hwb : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.ovLDP x = false)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdpPost (words k) x (lo u) (hi u) u)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat = 31 then
          (s.regs.gpr.setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds x.Rt2.toNat
            (hi (seeReset s))
        else ((s.regs.gpr.setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds
          x.Rt2.toNat (hi (seeReset s))).setIfInBounds x.Rn.toNat
          (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs
              + IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset x)) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset x else s.regs.SP_EL0) ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg, hsp, hb⟩ :=
    KitLdpPost.ldpPost_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hwb hne
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 (lo (seeReset s))
      (hi (seeReset s)) (hsl _ hsite) hend sep hcfg
  exact ⟨hpc, hg, hsp, hb⟩

/-- **The single-load step with its frames** at index `k`, any base (`SP` included): `Rt := val`
of the site state, the user registers kept, and the read frame. -/
theorem loadStepRB (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → siteLoadUB (words k) see dsz Rn off u)
    (hbind : ∀ u, Site k u → loadBindsB (words k) see dsz regsz sg Rn off (val u) u)
    (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat (val (seeReset s)) ∧
      SvebM1b.UserKeptV1 s.regs t.regs ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ :=
    KitLoad.loadU_gprB I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc x hx
      dsz regsz sg Rn Rt off hE hRt IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (val (seeReset s))
      (fun s0 h => ⟨(hsl _ hsite s0 h).1, (hsl _ hsite s0 h).2.1, hbind _ hsite s0 h,
        (hsl _ hsite s0 h).2.2⟩) hend
  have hu := loadU_userV1B I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc
    x hx dsz regsz sg Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (hsl _ hsite) hend
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, -⟩, hmt, -, -⟩ :=
    KitLoad.loadU_stepB I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf D hdata hcf E see ks hc x hx
      dsz regsz sg Rn Rt off hE IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? (seeReset s) q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q) ∧ t.regs = st.regs)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hc⟩ := hsl _ hsite s0 hr
        refine ⟨hb, hsp, fun st Dc e m => ?_⟩
        obtain ⟨v, t, hrun, hpost⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (hc st Dc e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hpost.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set see s0.regs) } st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hpost.1⟩)
      (fun _ st t h => by rw [h.2]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  exact ⟨hpc, hg, hu, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩

end Load
end CertiFFI.Card.Walk.Site
