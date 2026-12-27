/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.KitL1Step
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitLdpPostGpr`: the post-index load pair at the GPR file and SP (D1999; L3.4b)

`KitLdpPost.ldpPost_instr` at card level, as `SvebCardKit.ldp_gpr`: at EL0, with a planned paired
read at the base (`SP_EL0` for `Rn = 31`; the epilogue `ldp x29, x30, [sp], #imm`), the PC
advances by 4, `Xt`/`Xt2` get the low/high halves bound by `hreach`, and the base is written back
as `base + imm` (`SP_EL0` for `Rn = 31`, else `X[Rn]`).
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

private theorem wx_gpr (d : BitVec 5) (y : BitVec 64) (q : Regs) (hd : d.toNat ≠ 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).gpr = q.gpr.setIfInBounds d.toNat y
    := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  simp [hd]

private theorem wx_sp (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).SP_EL0 = q.SP_EL0 := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

/-- `postRegs` keeps the PC, `__BranchTaken` and the EL. -/
theorem postRegs_frame (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r)._PC = r._PC ∧
      Register.__BranchTaken.get (postRegs Rt Rt2 Rn a v r) = Register.__BranchTaken.get r ∧
      (postRegs Rt Rt2 Rn a v r).PSTATE.EL = r.PSTATE.EL := by
  have key : ∀ (y1 y2 : BitVec 64),
      let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2 y2
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt y1 r)
      r2._PC = r._PC ∧ Register.__BranchTaken.get r2 = Register.__BranchTaken.get r ∧
        r2.PSTATE = r.PSTATE := by
    intro y1 y2
    obtain ⟨p1, q1, e1⟩ := writeX64_frame Rt y1 r
    obtain ⟨p2, q2, e2⟩ := writeX64_frame Rt2 y2
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt y1 r)
    exact ⟨p2.trans p1, q2.trans q1, e2.trans e1⟩
  unfold postRegs
  dsimp only
  obtain ⟨p, q, e⟩ := key (IsaWitness.Forms.Impl.LdstKit.pval false
    (IsaWitness.Forms.Impl.LdstKit.halves 64 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
      (Sail.BitVec.castWidth v)).1) (IsaWitness.Forms.Impl.LdstKit.pval false
    (IsaWitness.Forms.Impl.LdstKit.halves 64 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
      (Sail.BitVec.castWidth v)).2)
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split
    · exact ⟨p, q, congrArg (·.EL) e⟩
    · exact ⟨p, q, congrArg (·.EL) e⟩
  · simp only [hR, ite_false]
    obtain ⟨p3, q3, e3⟩ := writeX64_frame Rn a (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
      Rt2 _ (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt _ r))
    split
    · obtain ⟨p', q', e'⟩ := speGPR_frame _
      exact ⟨p'.trans (p3.trans p), q'.trans (q3.trans q), by rw [e', e3, e]⟩
    · exact ⟨p3.trans p, q3.trans q, by rw [e3, e]⟩

/-- `postRegs`' GPR file: `pairRegs`' plus the writeback of a real base register. -/
theorem postRegs_gpr (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r).gpr = if Rn.toNat = 31 then (pairRegs Rt Rt2 v r).gpr
      else (pairRegs Rt Rt2 v r).gpr.setIfInBounds Rn.toNat a := by
  have hs : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr := fun _ => rfl
  unfold postRegs pairRegs
  dsimp only
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> split <;> simp only [hs]
  · simp only [hR, ite_false]
    split <;> split <;> simp only [hs, wx_gpr _ _ _ hR]

private theorem spe_sp (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q).SP_EL0 = q.SP_EL0 :=
  rfl

/-- `postRegs`' `SP_EL0`: the writeback for `Rn = 31`, else unchanged. -/
theorem postRegs_sp (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r).SP_EL0 = if Rn.toNat = 31 then a else r.SP_EL0 := by
  unfold postRegs
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [spe_sp]
  · simp only [hR, ite_false]
    split <;> simp only [spe_sp, wx_sp]

theorem baseVal_see (see : Int) (Rn : BitVec 5) (r : Regs) :
    baseVal Rn (Register.SEE.set see r) = baseVal Rn r := by
  unfold baseVal
  split
  · rfl
  · exact see_rd64 see Rn r

theorem baseVal_congr (Rn : BitVec 5) {r r' : Regs} (hg : r.gpr = r'.gpr)
    (hsp : r.SP_EL0 = r'.SP_EL0) : baseVal Rn r = baseVal Rn r' := by
  unfold baseVal
  split
  · exact hsp
  · rename_i h
    rw [rd64_of _ _ (by omega), rd64_of _ _ (by omega), hg]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **One `ldp` post-index step**: PC + 4, and `t` agrees with `postRegs` outside `endFp`. -/
theorem ldpPost_step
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpPost.form)
    (x : Forms.LoadStore.LdpPost.Fields) (hx : Forms.LoadStore.LdpPost.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : Forms.LoadStore.LdpPost.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs → st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
              Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
            true)).run st = .ok v t ∧ P v st t)
    (hframe : ∀ v st t, P v st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (postRegs x.Rt x.Rt2 x.Rn (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.LdpPost.form.seeIndex sExec.regs) +
          Forms.LoadStore.LdpPost.offset x) v t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, v, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    ldpPost_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hwb hne hpure P hreach
      endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := postRegs_frame x.Rt x.Rt2 x.Rn (baseVal x.Rn (Register.SEE.set
      Forms.LoadStore.LdpPost.form.seeIndex sExec.regs) +
    Forms.LoadStore.LdpPost.offset x) v t1.regs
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
  have hb : Register.__BranchTaken.get (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex
      sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

/-- **L3.4b `ldpPost_gpr`**: `ldp Xt, Xt2, [Xn|SP], #imm` (64-bit, little-endian, `Xt`, `Xt2`
real and distinct, no writeback overlap) at EL0 with a planned paired read at the base: PC + 4,
`Xt := lo`, `Xt2 := hi`, and the base written back as `base + imm` (`SP_EL0` for `Rn = 31`). -/
theorem ldpPost_gpr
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
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      PlannedReadPost st (baseVal x.Rn s.regs) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat = 31 then
          (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
        else ((s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds
          x.Rn.toNat (baseVal x.Rn s.regs + Forms.LoadStore.LdpPost.offset x)) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then baseVal x.Rn s.regs +
          Forms.LoadStore.LdpPost.offset x
        else s.regs.SP_EL0) := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨hPv, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    ldpPost_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hwb hne hpure
      (fun v st t => PlannedReadPost st (baseVal x.Rn st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        have hva : baseVal x.Rn st.regs = baseVal x.Rn s0.regs := by rw [e, baseVal_see]
        rw [baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        exact ⟨v, t, hrun, hva ▸ hpost, by rw [e]; exact hbe, hbind st t v e m hpost⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, v, hbase ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, postRegs_gpr, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) hRt hRt2, hPv.1,
      est, see_gpr, hg, hlo, hhi, baseVal_see, baseVal_congr _ hg hspE]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, postRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]

end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end
