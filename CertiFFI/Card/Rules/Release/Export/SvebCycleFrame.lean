/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebReachFrame
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import CertiFFI.Card.Rules.Release.Export.SvebRetArm
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import IsaWitness.ModelIface.Step.Export.InterruptView
import IsaWitness.Release.Export.UserSveReached

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp reach_el0ReadByte site_mem site_view)
public section
/-! [X] The EL0 read frame of a card's body cycle (example V3, P1a).

`cycle_el0ReadByte`: a cycle whose executing state `s0` is reached from `s` (`ReachExec`), whose
end state `t` has `s0`'s memory and `s`'s translation configuration, keeps every EL0 byte read,
under `ReadDescDisjoint s`. The fetch prefix only sets flags in descriptors it walked
(`reach_el0ReadByte`), and `t` then reads `s0`'s memory through `s0`'s configuration
(`fetchTaken`'s `cfgAt` equality).

`regForm_gprR` / `ret_gpr_KR`: `regForm_gpr` / `ret_gpr_K` that also name the executing state's
`ReachExec`, for cards that compose them with `cycle_el0ReadByte`. `ldp_gprR`: `ldp_gpr` with the
low-half frame (the planned read's walk updates miss EL0-readable bytes). `cfg_of_seeAgree`,
`el0_seeReset`: the card adapters from `S3Rebuild.next_agree` and to the cycle start. -/
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

section Frame
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

open IsaWitness.Std.Translate in
/-- **The cycle's EL0 read frame.** The executing state `s0` is reached from `s`, `t` has `s0`'s
memory and `s`'s configuration at every address: then `t` reads every EL0 byte as `s` does. -/
theorem cycle_el0ReadByte [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (hm : t.mem = s0.mem) (hcfg : ∀ q, cfgAt t q = cfgAt s q)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (x : BitVec 64) :
    el0ReadByte? t x = el0ReadByte? s x := by
  obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
  rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (cfg q).symm)
    hm x]
  exact reach_el0ReadByte hCL hS4 H reach sep x

end Frame

section SeeReset
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- A user cycle runs from `seeReset s` (`UserCycle`): the configuration at every address of its end
state `t` is `seeReset s`'s, from `rebuildLocs` agreement of the SEE-reset states
(`S3Rebuild.next_agree`'s form). -/
theorem cfg_of_seeAgree {s t : State}
    (h : Agree CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildLocs (seeReset s).regs
      (seeReset t).regs)
    (q : BitVec 64) : Translate.cfgAt t q = Translate.cfgAt (seeReset s) q :=
  (IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q).symm.trans
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.cfgAt_of_agree h q)

/-- `seeReset` keeps every EL0 byte read (it writes `SEE` only). -/
theorem el0_seeReset (s : State) (x : BitVec 64) :
    Translate.el0ReadByte? (seeReset s) x = Translate.el0ReadByte? s x :=
  IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
    (fun q => IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s q) rfl x

end SeeReset

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- `regForm_gpr`, also naming the executing state's `ReachExec` (for `cycle_el0ReadByte`). -/
theorem regForm_gprR
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : Vector (BitVec 64) 31 → BitVec 64)
    (hWg : ∀ r : Regs, (Wr r).gpr = r.gpr.setIfInBounds d (F r.gpr))
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d (F s.regs.gpr) := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, sMid, hreach, hp, hm, hmm, he, ha⟩ :=
    regForm_instr I hI hCL hS4 hP hClean hDraws H hcyc
    w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti InstrFrame.endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := hW (Register.SEE.set see sExec.regs)
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, hreach, hp, ?_, he.memPreserved.trans hmm, ?_⟩
  · have h3 := he.pcAdvance
    rw [hm, hWbt, hWpc] at h3
    rw [h3]
    have hb : Register.__BranchTaken.get (Register.SEE.set see sExec.regs) = false := by
      obtain ⟨_, _, r⟩ := hreach
      exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
        H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
    rw [hb, ← hpc]
    rfl
  · rw [gpr_of_endAgree (fun l hl => hm ▸ ha l hl), hWg, see_gpr, gpr_of_projRegs hp]


/-- `ldp_gpr` with the cycle's low-half EL0 read frame (under `ReadDescDisjoint s` and `s`'s
configuration at `t`): the walk updates miss EL0-readable bytes (`site_view`, `PlannedReadPost`). -/
theorem ldp_gprR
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
    (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (hx :
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31) (lo hi : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
                s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      PlannedReadPost st (s.regs.gpr[x.Rn.toNat]'(by omega) +
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? s q := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, hPv, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    ldp_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hRn hpure
      (fun v st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? s q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) ∧
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs
          + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hl, fun st D e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs := by rw [e]; rfl
        rw [← hva]
        have hc' := hc st D e m
        rw [← hva] at hc'
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run hc'
        obtain ⟨sF, drawn, reach⟩ := hr
        have hsv := site_view hCL hS4 H reach sep e m
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        have hreg := hpost.1
        obtain ⟨-, -, -, -, -, hfr⟩ := hpost.2
        have hc1 : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q := fun q =>
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            st t q hreg).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { s0 with regs := (Register.SEE.set
              IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } st q e).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 _ q))).trans (cfg q)
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hpost,
          by rw [e]; exact hbe, hbind st t v e m (hva ▸ hpost)⟩)
      (fun v st t hpost => by rw [hpost.2.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hrn : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs = s.regs.gpr[x.Rn.toNat]'(by
      omega) := by
    rw [est, see_rd64, rd64_of _ _ (by omega)]
    simp only [hg]
  refine ⟨st, t1, v, hrn ▸ hPv, hmt, hpc, ?_, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩
  rw [gpr_of_endAgree ha, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) hRt hRt2, hPv.1, est, see_gpr, hg,
    hlo, hhi]

open IsaWitness.Forms.Impl IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
  IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv in
/-- `ret_gpr_K`, also naming the executing state's `ReachExec` (for `cycle_el0ReadByte`). -/
theorem ret_gpr_KR {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.Branch.RET.form)
    (x : Forms.Branch.RET.Fields) (hx : Forms.Branch.RET.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs →
        btiFault s' = false)
    (h30 : x.Rn = 30#5) (hlow : (s.regs.gpr[30]).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = s.regs.gpr[30] ∧ t.regs.gpr = s.regs.gpr ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.Branch.RET.data rfl w' hcf x hx
        (BtiShape Forms.Branch.RET.form.seeIndex [4009]
            (IsaWitness.Forms.Impl.Forms.Branch.Return.program x.Rn))
        (btiCases_shapeG Forms.Branch.RET.exec Forms.Branch.RET.form.seeIndex [4009] x _ rfl real)
            d' hd' c' hc'
    have hb0 := hbti sX hreach0
    obtain ⟨-, -, eu, -, -⟩ := site_mem Forms.Branch.RET.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs } := eu.1.1.1.1
    have hFr : ExecFrame (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) := eu.1.1.2.1
    have hgcs0 : featureAt (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) .FEAT_GCS =
        false := IsaWitness.Release.Export.ExcCallOk.gcsOff
      (s := { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs })
      (IsaWitness.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
    have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret sX Forms.Branch.RET.form.seeIndex
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧
          t1.regs._PC = IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress
            (retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs))
            (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue x.Rn.toNat
              (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs)) ∧
          Register.__BranchTaken.get t1.regs = true ∧
          t1.regs.gpr = sX.regs.gpr ∧ t1.mem = sX.mem := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s'.regs = false := by
        rw [e']; exact IsaWitness.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
      obtain ⟨t1, hok, u', ⟨-, ug, um⟩, ht, hm⟩ := ret_prog_run_K x.Rn s' hgcs
        (fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧ st.mem = sX.mem)
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hWK, by rw [h1, e']; rfl, h2.trans m'⟩)
        (fun st op ⟨hs, hg, hmm⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm⟩)
      refine ⟨t1, hrun.trans hok, ?_, ?_, ?_, hm.trans um⟩
      · rw [ht, e']; rfl
      · rw [ht]; rfl
      · rw [ht]; exact ug
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hpc, hbt, hg1, hm1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
      refine ⟨?_, ?_, sExec, hreach0, hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance]
        simp only [hbt, ↓reduceIte]
        rw [hpc, h30]
        have hv : IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue (30#5).toNat
            (Register.SEE.set Forms.Branch.RET.form.seeIndex sExec.regs) = s.regs.gpr[30] := by
          simp [IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue, hg]
        rw [hv, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.SvebM1b
