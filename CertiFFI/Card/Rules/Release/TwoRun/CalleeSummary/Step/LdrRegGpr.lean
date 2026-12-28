/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegKit
public import IsaWitness.Release.Export.KitLoadUGprFacts
import IsaWitness.Release.Export.UserSveReached
/-!
# `Step.LdrRegGpr`: register-offset single loads at the GPR file (D2436; kit L3.2R)

`KitLoadReg.regLoad_instr` at card level, as `KitLoad.loadU_gpr`: with the cycle at EL0 and the
read a PLANNED read (`ReadReady`, non-pair), one register-offset single load (`regLoadProg dsz regsz
sg Rn Rt Rm ext sh`, `Rn ≠ SP`, `Rt ≠ XZR`) advances the PC by 4, leaves memory as the planned read
does (`PlannedReadPost`: bytes from the plan, at `X[Rn] + regOff Rm ext sh`, `dbytes dsz` bytes),
and sets `X[Rt]` to the value `val` that `hreach` binds to `loadVal` of the read bytes.
-/

open IsaWitness.Release.Export.KitLoad (loadRegs loadRegs_frame loadRegs_gpr)
open IsaWitness.Release.Export.SvebM1b (gpr_of_endAgree gpr_of_projRegs rd64_of see_gpr see_rd64)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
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

/-- **One `regLoad` step.** Under `regLoad_instr`'s hypotheses, with the cycle at EL0 and the read
keeping the PC, `__BranchTaken` and the EL (`hframe`): the PC advances by 4, and `t` agrees with
`loadRegs` of the post-read registers outside `endFp`. -/
theorem regLoad_step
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = regDecode true b ks' (regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs +
          regOff Rm ext sh s0.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc
            (Register.SEE.set see s0.regs)))).run st = .ok v t ∧ P v st t)
    (hframe : ∀ v st t, P v st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set see sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
          (Sail.BitVec.castWidth v)) t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, v, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    regLoad_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf Dp see ks ks' hc x hx dsz
      regsz sg Rn Rt Rm ext sh hD hRn hpure P hreach endFp hend
  obtain ⟨hWpc, hWbt, hWps⟩ := loadRegs_frame Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz
    sg (Sail.BitVec.castWidth v)) t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe v st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWps, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, st, t1, v, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc, hFbt, hFpc, est] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get (Register.SEE.set see sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

/-- **L3.2R `regLoad_gpr`**: a register-offset single load (`Rn ≠ SP`, `Rt ≠ XZR`) at EL0 with a
planned read: the planned read at `X[Rn] + regOff Rm ext sh` (`dbytes dsz` bytes), PC + 4, and
`X[Rt] := val`, where `hreach` binds `val` to `loadVal dsz regsz sg` of the read bytes. -/
theorem regLoad_gpr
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
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      PlannedReadPost st (s.regs.gpr[Rn.toNat]'(by omega) + regOff Rm ext sh s.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat val := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨hPv, hval⟩, hmt, hpc, ha⟩ :=
    regLoad_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf Dp see ks ks' hc x hx
      dsz regsz sg Rn Rt Rm ext sh hD hRn hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs
          + regOff Rm ext sh st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t ∧
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val)
      (fun s0 hr => by
        obtain ⟨hb, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, fun st Dc e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs := by rw [e]; rfl
        have hvo : regOff Rm ext sh st.regs = regOff Rm ext sh s0.regs := by rw [e]; rfl
        obtain ⟨v, t, hrun, hpost⟩ := plannedReadU_run (hc st Dc e m)
        exact ⟨v, t, hrun, hva ▸ hvo ▸ hpost, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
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
  refine ⟨st, t1, v, hrn ▸ hro ▸ hPv, hmt, hpc, ?_⟩
  rw [gpr_of_endAgree ha, loadRegs_gpr _ _ _ hRt, hPv.1, est, see_gpr, hg, hval]

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
end
