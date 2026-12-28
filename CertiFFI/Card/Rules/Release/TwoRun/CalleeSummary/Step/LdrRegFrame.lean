/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegGpr
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitLoadR
/-!
# `Step.LdrRegFrame`: the frames of the register-offset loads (D2436; kit L3R frames)

The `KitLoadFrame` / `KitLoadR` twins for `regLoadProg` (`Rn ≠ SP`):
- `regLoad_userV1R`: every register-offset single load keeps `UserKeptV1` (as
  `KitLoad.loadU_userV1R`);
- `regLoad_gprR`: `regLoad_gpr` with the cycle's low-half EL0 read frame (as `KitLoad.loadU_gprR`):
  under `ReadDescDisjoint s` and `s`'s configuration at `t`, every low EL0-readable byte reads at
  `t` as at `s`.
-/

open IsaWitness.Release.Export.KitLoad (extraKept_loadRegs loadRegs_gpr userKept_loadRegs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept UserKept UserKeptV1 extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans gpr_of_endAgree gpr_of_projRegs rd64_of see_gpr see_rd64 userKept_cycle userKept_of_endAgree userKept_see userKept_trans)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp reach_regs site_view)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.KitLoad IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **`regLoad_userV1R`**: every register-offset single load (`Rn ≠ SP`) keeps `UserKeptV1`. -/
theorem regLoad_userV1R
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
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = regDecode true b ks' (regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs + regOff Rm ext sh s0.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    regLoad_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf Dp see ks ks' hc x hx
      dsz regsz sg Rn Rt Rm ext sh hD hRn hpure
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hc⟩ := hreach s0 hr
        refine ⟨hb, fun st Dc e m => ?_⟩
        obtain ⟨v, t, hrun, hpost⟩ := plannedReadU_run (hc st Dc e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = s.regs.PSTATE := by rw [est] at hPs; exact hPs
  have hU1 : UserKept sExec.regs t1.regs := by rw [hPr, est]; exact userKept_see _ _
  have hX1 : ExtraKept sExec.regs t1.regs := by rw [hPr, est]; exact extraKept_see _ _
  exact ⟨userKept_cycle hp hs0 hcyc.2.2.2 (userKept_trans hU1 (userKept_trans
      (userKept_loadRegs _ _ _) (userKept_of_endAgree (fun l hl => ha l hl)))),
    extraKept_trans (extraKept_of_prefix hp hPx) (extraKept_trans hX1 (extraKept_trans
      (extraKept_loadRegs _ _ _) (extraKept_of_endAgree (fun l hl => ha l hl))))⟩


/-- `regLoad_gpr` with the cycle's low-half EL0 read frame (as `KitLoad.loadU_gprR`). -/
theorem regLoad_gprR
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
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = regDecode true b ks' (regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure) (val : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs +
          regOff Rm ext sh s0.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 →
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs + regOff Rm ext sh s0.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      PlannedReadPost st (s.regs.gpr[Rn.toNat]'(by omega) + regOff Rm ext sh s.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat val ∧
      ∀ q : BitVec 64, q.getLsbD 55 = false →
        Translate.el0ReadByte? t q = Translate.el0ReadByte? s q := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨⟨hfr, hc1⟩, hPv, hval⟩, hmt, hpc, ha⟩ :=
    regLoad_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf Dp see ks ks' hc x hx
      dsz regsz sg Rn Rt Rm ext sh hD hRn hpure
      (fun v st t => ((∀ q : BitVec 64, q.getLsbD 55 = false →
          Translate.el0ReadByte? t q = Translate.el0ReadByte? s q) ∧
          ∀ q, Translate.cfgAt t q = Translate.cfgAt s q) ∧
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs
          + regOff Rm ext sh st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t ∧
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val)
      (fun s0 hr => by
        obtain ⟨hb, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, fun st Dc e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs := by rw [e]; rfl
        have hvo : regOff Rm ext sh st.regs = regOff Rm ext sh s0.regs := by rw [e]; rfl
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
        exact ⟨v, t, hrun, ⟨fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), hc1⟩, hva ▸ hvo ▸ hpost,
          hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.2.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hrn : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
      s.regs.gpr[Rn.toNat]'(by omega) := by
    rw [est, see_rd64, rd64_of _ _ (by omega)]
    simp only [hg]
  have hro : regOff Rm ext sh st.regs = regOff Rm ext sh s.regs := by
    rw [est]
    unfold regOff
    simp only [IsaWitness.Std.Forms.AddSubShift.rd64, see_gpr, hg]
  refine ⟨st, t1, v, hrn ▸ hro ▸ hPv, hmt, hpc, ?_, fun q hq => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (hcfg q).trans (hc1 q).symm)
      hmt q]
    exact hfr q hq⟩
  rw [gpr_of_endAgree ha, loadRegs_gpr _ _ _ hRt, hPv.1, est, see_gpr, hg, hval]


end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
end
