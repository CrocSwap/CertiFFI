/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadPost
public import CertiFFI.Card.Rules.Release.Export.KitLoadUGpr
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.KitL1Step
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitLoadPostGpr`: single loads with base writeback at the GPR file and SP

`KitLoadPost.loadWb_instr` at card level, as `KitLdpPost.ldpPost_gpr` for the
pair: at EL0, with a planned read of `dbytes dsz` bytes at the base
(post-index) or base plus offset (pre-index), the PC advances by 4, `X[Rt]`
gets the value `hreach` binds to `loadVal` of the read bytes, and the base
is written back as base plus offset (`SP_EL0` for `Rn = 31`, else `X[Rn]`,
written after `Rt`).
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
namespace CertiFFI.Card.Rules.Release.Export.KitLoadPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitLdpPost (baseVal_see baseVal_congr)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
set_option autoImplicit false

private theorem wx_gpr (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).gpr = q.gpr.setIfInBounds d.toNat y
    := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split
  · rename_i h; simp [Vector.setIfInBounds, Array.setIfInBounds, h]
  · rfl

private theorem wx_sp (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).SP_EL0 = q.SP_EL0 := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem spe_sp (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q).SP_EL0 = q.SP_EL0 :=
  rfl

/-- `wbRegs` keeps the PC, `__BranchTaken` and the EL. -/
theorem wbRegs_frame (Rt Rn : BitVec 5) (val a : BitVec 64) (r : Regs) :
    (wbRegs Rt Rn val a r)._PC = r._PC ∧
      Register.__BranchTaken.get (wbRegs Rt Rn val a r) = Register.__BranchTaken.get r ∧
      (wbRegs Rt Rn val a r).PSTATE.EL = r.PSTATE.EL := by
  obtain ⟨p, q, e⟩ := writeX64_frame Rt val r
  unfold wbRegs
  dsimp only
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split
    · exact ⟨p, q, congrArg (·.EL) e⟩
    · exact ⟨p, q, congrArg (·.EL) e⟩
  · simp only [hR, ite_false]
    obtain ⟨p3, q3, e3⟩ := writeX64_frame Rn a
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r)
    split
    · obtain ⟨p', q', e'⟩ := speGPR_frame
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a
          (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r))
      exact ⟨p'.trans (p3.trans p), q'.trans (q3.trans q), by rw [e', e3, e]⟩
    · exact ⟨p3.trans p, q3.trans q, by rw [e3, e]⟩

/-- `wbRegs`' GPR file: `X[Rt] := val` (nothing for `Rt = 31`), then the
writeback of a real base register. -/
theorem wbRegs_gpr (Rt Rn : BitVec 5) (val a : BitVec 64) (r : Regs) :
    (wbRegs Rt Rn val a r).gpr = if Rn.toNat = 31 then r.gpr.setIfInBounds Rt.toNat val
      else (r.gpr.setIfInBounds Rt.toNat val).setIfInBounds Rn.toNat a := by
  have hs : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr := fun _ => rfl
  unfold wbRegs
  dsimp only
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [hs, wx_gpr]
  · simp only [hR, ite_false]
    split <;> simp only [hs, wx_gpr]

/-- `wbRegs`' `SP_EL0`: the writeback for `Rn = 31`, else unchanged. -/
theorem wbRegs_sp (Rt Rn : BitVec 5) (val a : BitVec 64) (r : Regs) :
    (wbRegs Rt Rn val a r).SP_EL0 = if Rn.toNat = 31 then a else r.SP_EL0 := by
  unfold wbRegs
  dsimp only
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [spe_sp]
  · simp only [hR, ite_false]
    split <;> simp only [spe_sp, wx_sp]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- One step of a single load with base writeback: PC + 4, and `t` agrees
with `wbRegs` of the post-read registers outside `endFp`. -/
theorem loadWb_step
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
    (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog real x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 →
        IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.read
          (accessAt post (baseVal Rn (Register.SEE.set see s0.regs)) off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc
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
        Agree [l] (wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
          (Sail.BitVec.castWidth v)) (baseVal Rn (Register.SEE.set see sExec.regs) + off)
          t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, v, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    loadWb_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf x hx see ks l1 l2 dsz
      regsz sg Rn Rt off post tc hshape hpure P hreach endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := wbRegs_frame Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    regsz sg (Sail.BitVec.castWidth v)) (baseVal Rn (Register.SEE.set see sExec.regs) + off)
    t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe v st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel, hFel, est] at h1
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

/-- A single load with base writeback at the GPR file: the planned read at
the access address, PC + 4, `X[Rt] := val`, then the base written back as
base plus offset (`SP_EL0` for `Rn = 31`). For `Rn = Rt ≠ 31` the stated GPR
file has the writeback value at that register; the decode instances exclude
that case. -/
theorem loadWb_gpr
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
    (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog real x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (val : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 →
        IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        PlannedReadPost st (accessAt post (baseVal Rn s0.regs) off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 →
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (accessAt post (baseVal Rn s0.regs) off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      PlannedReadPost st (accessAt post (baseVal Rn s.regs) off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if Rn.toNat = 31 then s.regs.gpr.setIfInBounds Rt.toNat val
        else (s.regs.gpr.setIfInBounds Rt.toNat val).setIfInBounds Rn.toNat
          (baseVal Rn s.regs + off)) ∧
      t.regs.SP_EL0 = (if Rn.toNat = 31 then baseVal Rn s.regs + off else s.regs.SP_EL0) := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨hPv, hval⟩, hmt, hpc, ha⟩ :=
    loadWb_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf x hx see ks l1 l2 dsz
      regsz sg Rn Rt off post tc hshape hpure
      (fun v st t => PlannedReadPost st (accessAt post (baseVal Rn st.regs) off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t ∧
        IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, fun st Dc e m => ?_⟩
        have hva : baseVal Rn st.regs = baseVal Rn s0.regs := by rw [e, baseVal_see]
        rw [baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (hc st Dc e m)
        exact ⟨v, t, hrun, hva ▸ hpost, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal Rn st.regs = baseVal Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsee : ∀ r : Regs, (Register.SEE.set see r).SP_EL0 = r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, v, hbase ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, wbRegs_gpr, hPv.1, est, see_gpr, hg, hval, baseVal_see,
      baseVal_congr _ hg hspE]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, wbRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]

end CertiFFI.Card.Rules.Release.Export.KitLoadPost
end
