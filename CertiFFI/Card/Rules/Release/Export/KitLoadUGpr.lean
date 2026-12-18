/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadU
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitLoadUGpr`: unsigned-offset single loads at the GPR file (D1999; kit L3.2)

`KitLoadU.loadU_instr` at card level, as `SvebCardKit.ldp_gpr` for `ldp`: with the cycle at EL0 and
the read a PLANNED read (`ReadReady`, non-pair), one unsigned-offset single load
(`loadUProg dsz regsz sg Rn Rt off`, `Rn ≠ SP`, `Rt ≠ XZR`) advances the PC by 4, leaves memory as
the planned read does (`PlannedReadPost`: bytes from the plan, at `X[Rn] + off`, `dbytes dsz`
bytes), and sets `X[Rt]` to the value `val` that `hreach` binds to `loadVal` of the read bytes.
The value lemmas (`loadVal` per width and signedness) are separate.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitLoad
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- `loadRegs` keeps the PC, `__BranchTaken` and `PSTATE`. -/
theorem loadRegs_frame (Rt : BitVec 5) (v : BitVec 64) (r : Regs) :
    (loadRegs Rt v r)._PC = r._PC ∧
      Register.__BranchTaken.get (loadRegs Rt v r) = Register.__BranchTaken.get r ∧
      (loadRegs Rt v r).PSTATE = r.PSTATE := by
  obtain ⟨p, q, e⟩ := writeX64_frame Rt v r
  unfold loadRegs
  dsimp only
  split
  · obtain ⟨p', q', e'⟩ := speGPR_frame (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt v r)
    exact ⟨p'.trans p, q'.trans q, e'.trans e⟩
  · exact ⟨p, q, e⟩

/-- `loadRegs` at a real register `Rt` sets `X[Rt]` and no other GPR. -/
theorem loadRegs_gpr (Rt : BitVec 5) (v : BitVec 64) (r : Regs) (hRt : Rt.toNat ≠ 31) :
    (loadRegs Rt v r).gpr = r.gpr.setIfInBounds Rt.toNat v := by
  have hw : (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt v r).gpr =
      r.gpr.setIfInBounds Rt.toNat v := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    simp [hRt]
  have hs : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr := fun _ => rfl
  unfold loadRegs
  dsimp only
  split <;> simp only [hs, hw]

/-- `plannedRead_run` for the single (non-pair) read call `Mem.Call.read`. -/
theorem plannedReadU_run
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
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
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (h : IsaWitness.Std.Leak.ReadReady s va acc n false) :
    ∃ v t, (Call.mem (Mem.Call.read va n acc)).run s = .ok v t ∧
      PlannedReadPost s va n v t := by
  obtain ⟨c, plan, hI, hA, hM, hsz, hps, hsc, hpe, hpo, hbk, hlt, hord, -, hlow⟩ := h
  obtain ⟨v, t, hrun, hrd, -, -, -, hby, hmem, -⟩ :=
    IsaWitness.Std.Mem.Store.SvebM1b.readCallPlan s va acc n false c plan hI hA hM hsz hps hsc
      hpe hpo hbk hlt hord
  exact ⟨v, t, hrd rfl, readCallPlan_regs hI hA hM hsz hps hsc hpe hpo hbk hlt hord hrun,
    c, plan, hpe, hby, hmem, fun hdis =>
      (readFrameOfPlan hI hA hM hsz hps hsc hpe hpo hbk hlt hord hlow hdis (Or.inl hrun)).2⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **One `loadU` step.** Under `loadU_instr`'s hypotheses, with the cycle at EL0 and the read
keeping the PC, `__BranchTaken` and the EL (`hframe`): the PC advances by 4, and `t` agrees with
`loadRegs` of the post-read registers outside `endFp`. -/
theorem loadU_step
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
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs +
          off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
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
    loadU_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx dsz regsz
      sg Rn Rt off hE hRn hpure P hreach endFp hend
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

/-- **L3.2 `loadU_gpr`**: an unsigned-offset single load (`Rn ≠ SP`, `Rt ≠ XZR`) at EL0 with a
planned read: the planned read at `X[Rn] + off` (`dbytes dsz` bytes), PC + 4, and `X[Rt] := val`,
where `hreach` binds `val` to `loadVal dsz regsz sg` of the read bytes. -/
theorem loadU_gpr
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
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      PlannedReadPost st (s.regs.gpr[Rn.toNat]'(by omega) + off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds Rt.toNat val := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨hPv, hval⟩, hmt, hpc, ha⟩ :=
    loadU_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf E see ks hc x hx dsz
      regsz sg Rn Rt off hE hRn hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs
          + off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t ∧
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val)
      (fun s0 hr => by
        obtain ⟨hb, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, fun st Dc e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs := by rw [e]; rfl
        obtain ⟨v, t, hrun, hpost⟩ := plannedReadU_run (hc st Dc e m)
        exact ⟨v, t, hrun, hva ▸ hpost, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hrn : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn st.regs =
      s.regs.gpr[Rn.toNat]'(by omega) := by
    rw [est, see_rd64, rd64_of _ _ (by omega)]
    simp only [hg]
  refine ⟨st, t1, v, hrn ▸ hPv, hmt, hpc, ?_⟩
  rw [gpr_of_endAgree ha, loadRegs_gpr _ _ _ hRt, hPv.1, est, see_gpr, hg, hval]

end CertiFFI.Card.Rules.Release.Export.KitLoad
end
