/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadUGpr
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
public import CertiFFI.Card.Rules.Release.Export.SvebCycleFrame

/-!
# `Release.Export.KitLoadR`: the kit loads with the cycle's EL0 read frame (D1999; L3)

`KitLoad.loadU_gprR` and `KitLdpPost.ldpPost_gprR`: `loadU_gpr` / `ldpPost_gpr` that also give the
cycle's low-half EL0 read frame, as `SvebM1b.ldp_gprR` for the offset pair. Under
`ReadDescDisjoint s` and `s`'s configuration at `t`, every low EL0-readable byte reads at `t` as
at `s`: the fetch prefix (`site_view`) and the planned read's walk updates (`PlannedReadPost`) miss
them. This is the per-load input of the card's own-write view (`KitMem.ownWrites_flag`).
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp site_view)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.KitLoad

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- `loadU_gpr` with the cycle's low-half EL0 read frame (as `SvebM1b.ldp_gprR`). -/
theorem loadU_gprR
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
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure) (val : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs + off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 →
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs + off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      PlannedReadPost st (s.regs.gpr[Rn.toNat]'(by omega) + off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat val ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? s q := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, hPv, hval⟩, hmt, hpc, ha⟩ :=
    loadU_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf E see ks hc x hx dsz
      regsz sg Rn Rt off hE hRn hpure
      (fun v st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? s q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) ∧
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs
          + off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t ∧
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val)
      (fun s0 hr => by
        obtain ⟨hb, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, fun st Dc e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs := by rw [e]; rfl
        obtain ⟨v, t, hrun, hpost⟩ := plannedReadU_run (hc st Dc e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hpost.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set see s0.regs) } st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hva ▸ hpost,
          hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.2.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hrn : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
      s.regs.gpr[Rn.toNat]'(by omega) := by
    rw [est, see_rd64, rd64_of _ _ (by omega)]
    simp only [hg]
  refine ⟨st, t1, v, hrn ▸ hPv, hmt, hpc, ?_, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩
  rw [gpr_of_endAgree ha, loadRegs_gpr _ _ _ hRt, hPv.1, est, see_gpr, hg, hval]

end CertiFFI.Card.Rules.Release.Export.KitLoad

namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- `ldpPost_gpr` with the cycle's low-half EL0 read frame (as `SvebM1b.ldp_gprR`). -/
theorem ldpPost_gprR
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
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.LdpPost.form)
    (x : Forms.LoadStore.LdpPost.Fields) (hx : Forms.LoadStore.LdpPost.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : Forms.LoadStore.LdpPost.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31) (lo hi : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex
          s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (baseVal x.Rn s0.regs) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (baseVal x.Rn s0.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
              Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      PlannedReadPost st (baseVal x.Rn s.regs) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat = 31 then
          (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
        else ((s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds
          x.Rn.toNat (baseVal x.Rn s.regs + Forms.LoadStore.LdpPost.offset x)) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then baseVal x.Rn s.regs +
          Forms.LoadStore.LdpPost.offset x
        else s.regs.SP_EL0) ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? s q := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, hPv, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    ldpPost_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hwb hne hpure
      (fun v st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? s q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) ∧
        PlannedReadPost st (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        have hva : baseVal x.Rn st.regs = baseVal x.Rn s0.regs := by rw [e, baseVal_see]
        rw [baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hpost.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs) }
                st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hva ▸ hpost,
          by rw [e]; exact hbe, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.2.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, v, hbase ▸ hPv, hmt, hpc, ?_, ?_, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩
  · rw [gpr_of_endAgree ha, postRegs_gpr, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) hRt hRt2, hPv.1,
      est, see_gpr, hg, hlo, hhi, baseVal_see, baseVal_congr _ hg hspE]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, postRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]

end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end
