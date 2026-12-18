/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStpMem
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
public import CertiFFI.Card.Rules.Release.Export.KitStoreUGpr
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitStpGpr`: the store pair at the GPR file and SP (Doug D1999; kit L3)

`KitStp.stpOff_instr` / `stpPre_instr` at card level, as `KitLdpPost.ldpPost_gpr`: at EL0,
little-endian, with the paired write a planned write in one 16-byte quantity, the PC advances by
4, memory is `KitMem.PlannedWritePost` of the write of `stpLE X[Rt] X[Rt2]` (`Xt` the low 8
bytes, `Xt2` the high 8: `stpLE_lo`, `stpLE_hi`) at `base + imm`, and the GPR file is unchanged
except, for pre-index, the writeback `base + imm` (`SP_EL0` for `Rn = 31`, else `X[Rn]`).
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
set_option autoImplicit false

/-- The little-endian pair data: `Xt` in the low 8 bytes, `Xt2` in the high 8. -/
def stpLE (d1 d2 : BitVec 64) : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull 64 false d1 d2)

theorem stpData_le (Rt Rt2 : BitVec 5) (r : Regs)
    (hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd r = false) :
    stpData Rt Rt2 r = stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt2 r) := by
  unfold stpData stpLE
  rw [hbe]

theorem stpLE_lo (d1 d2 : BitVec 64) : (stpLE d1 d2).extractLsb' 0 64 = d1 := by
  show (d2 ++ d1).extractLsb' 0 64 = d1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split <;> first | omega | rfl | (congr 1; omega)

theorem stpLE_hi (d1 d2 : BitVec 64) : (stpLE d1 d2).extractLsb' 64 64 = d2 := by
  show (d2 ++ d1).extractLsb' 64 64 = d2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split <;> first | omega | rfl | (congr 1; omega)

private theorem wx_gpr (d : BitVec 5) (y : BitVec 64) (q : Regs) (hd : d.toNat ≠ 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).gpr = q.gpr.setIfInBounds d.toNat y
    := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  simp [hd]

private theorem wx_sp (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).SP_EL0 = q.SP_EL0 := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem spe_sp (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q).SP_EL0 = q.SP_EL0 :=
  rfl

private theorem spe_gpr (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr :=
  rfl

/-- `stpRegs` keeps the PC, `__BranchTaken` and the EL. -/
theorem stpRegs_frame (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs) :
    (stpRegs Rn wb a r)._PC = r._PC ∧
      Register.__BranchTaken.get (stpRegs Rn wb a r) = Register.__BranchTaken.get r ∧
      (stpRegs Rn wb a r).PSTATE.EL = r.PSTATE.EL := by
  have key : ∀ q : Regs, q._PC = r._PC → Register.__BranchTaken.get q =
      Register.__BranchTaken.get r → q.PSTATE = r.PSTATE →
      (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q)._PC
        = r._PC ∧
      Register.__BranchTaken.get
        (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q) =
        Register.__BranchTaken.get r ∧
      (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q
        else q).PSTATE.EL = r.PSTATE.EL := by
    intro q p b e
    split
    · obtain ⟨p', b', e'⟩ := speGPR_frame q
      exact ⟨p'.trans p, b'.trans b, by rw [e', e]⟩
    · exact ⟨p, b, by rw [e]⟩
  unfold stpRegs
  dsimp only
  cases wb
  · exact key r rfl rfl rfl
  · by_cases hR : Rn.toNat = 31
    · simp only [hR, ite_true]
      exact key _ rfl rfl rfl
    · simp only [hR, ite_false, ite_true]
      obtain ⟨p, b, e⟩ := writeX64_frame Rn a r
      exact key _ p b e

/-- `stpRegs`' GPR file: unchanged, but for the writeback of a real base register. -/
theorem stpRegs_gpr (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs) :
    (stpRegs Rn wb a r).gpr = if wb ∧ Rn.toNat ≠ 31 then r.gpr.setIfInBounds Rn.toNat a
      else r.gpr := by
  unfold stpRegs
  dsimp only
  cases wb
  · simp only [Bool.false_eq_true, ite_false, false_and]
    split <;> rfl
  · by_cases hR : Rn.toNat = 31
    · simp only [hR, ite_true, ne_eq, not_true_eq_false, and_false, ite_false]
      split <;> rfl
    · simp only [hR, ite_false, ite_true, ne_eq, not_false_eq_true, and_self]
      split <;> simp only [spe_gpr, wx_gpr _ _ _ hR]

/-- `stpRegs`' `SP_EL0`: the writeback for `Rn = 31`, else unchanged. -/
theorem stpRegs_sp (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs) :
    (stpRegs Rn wb a r).SP_EL0 = if wb ∧ Rn.toNat = 31 then a else r.SP_EL0 := by
  unfold stpRegs
  dsimp only
  cases wb
  · simp only [Bool.false_eq_true, ite_false, false_and]
    split <;> rfl
  · by_cases hR : Rn.toNat = 31
    · simp only [hR, ite_true, and_self]
      split <;> rfl
    · simp only [hR, ite_false, ite_true, and_false]
      split <;> simp only [spe_sp, wx_sp]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **One `stpOff` step**: PC + 4, and `t` agrees with `stpRegs` outside `endFp`. -/
theorem stpOff_step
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
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) +
              Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D
            (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)) true
          (stpData x.Rt x.Rt2
            (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)))).run st =
          .ok () t ∧ P st t)
    (hframe : ∀ st t, P st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (stpRegs x.Rn false (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    stpOff_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure P hreach
      endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := stpRegs_frame x.Rn false (baseVal x.Rn (Register.SEE.set
      Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
    Forms.LoadStore.StpOffset.offset x) t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, st, t1, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc, hFbt, hFpc, est] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
      sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl


/-- **One `stpPre` step**: PC + 4, and `t` agrees with `stpRegs` outside `endFp`. -/
theorem stpPre_step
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) +
              Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)) true
          (stpData x.Rt x.Rt2
            (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)))).run st =
          .ok () t ∧ P st t)
    (hframe : ∀ st t, P st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State),
      projRegs sExec = projRegs s ∧ st.regs = Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (stpRegs x.Rn true (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    stpPre_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure P hreach
      endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := stpRegs_frame x.Rn true (baseVal x.Rn (Register.SEE.set
      Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
    Forms.LoadStore.StpPre.offset x) t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, st, t1, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc, hFbt, hFpc, est] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
      sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl


/-- **L3 `stpOff_gpr`**: `stp Xt, Xt2, [Xn|SP, #imm]` (64-bit, little-endian, no writeback overlap)
at EL0 with the paired write a planned write in one 16-byte quantity: PC + 4, memory as
`PlannedWritePost` of `stpLE X[Rt] X[Rt2]` at `base + imm`, GPRs and `SP_EL0` unchanged. -/
theorem stpOff_gpr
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
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
          s0.regs) = false ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State),
      PlannedWritePost st (baseVal x.Rn s.regs + Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨sExec, st, t1, hp, est, mst, ⟨hPv, hbe⟩, hmt, hpc, ha⟩ :=
    stpOff_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hov hpure
      (fun st t => PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hc⟩ := hready s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        obtain ⟨hW, hal2, hq⟩ := hc st D e m
        obtain ⟨t', hrun, hpost⟩ := writePCall_post hW rfl rfl hal2 hq _
        refine ⟨t', ?_, hpost, by rw [e]; exact hbe⟩
        rw [← e]
        exact hrun)
      (fun st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsg : st.regs.gpr = s.regs.gpr := by rw [est, see_gpr, hg]
  have hdata : stpData x.Rt x.Rt2 st.regs = stpLE
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs) := by
    rw [stpData_le _ _ _ hbe, storeData_congr 64 x.Rt hsg, storeData_congr 64 x.Rt2 hsg]
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, hbase ▸ hdata ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, stpRegs_gpr, hPv.1, est, see_gpr, hg, baseVal_see,
      baseVal_congr _ hg hspE]
    simp only [Bool.false_eq_true, false_and, ite_false]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, stpRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]
    simp only [Bool.false_eq_true, false_and, ite_false]

/-- **L3 `stpPre_gpr`**: `stp Xt, Xt2, [Xn|SP, #imm]!` (64-bit, little-endian, no writeback overlap)
at EL0 with the paired write a planned write in one 16-byte quantity: PC + 4, memory as
`PlannedWritePost` of `stpLE X[Rt] X[Rt2]` at `base + imm`, the base written back as `base +
imm` (`SP_EL0` for `Rn = 31`). -/
theorem stpPre_gpr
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
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
          s0.regs) = false ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State),
      PlannedWritePost st (baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat ≠ 31 then s.regs.gpr.setIfInBounds x.Rn.toNat
          (baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x) else s.regs.gpr) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
          baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x else s.regs.SP_EL0) := by
  obtain ⟨sExec, st, t1, hp, est, mst, ⟨hPv, hbe⟩, hmt, hpc, ha⟩ :=
    stpPre_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hov hpure
      (fun st t => PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hc⟩ := hready s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        obtain ⟨hW, hal2, hq⟩ := hc st D e m
        obtain ⟨t', hrun, hpost⟩ := writePCall_post hW rfl rfl hal2 hq _
        refine ⟨t', ?_, hpost, by rw [e]; exact hbe⟩
        rw [← e]
        exact hrun)
      (fun st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsg : st.regs.gpr = s.regs.gpr := by rw [est, see_gpr, hg]
  have hdata : stpData x.Rt x.Rt2 st.regs = stpLE
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs) := by
    rw [stpData_le _ _ _ hbe, storeData_congr 64 x.Rt hsg, storeData_congr 64 x.Rt2 hsg]
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, hbase ▸ hdata ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, stpRegs_gpr, hPv.1, est, see_gpr, hg, baseVal_see,
      baseVal_congr _ hg hspE]
    simp only [true_and]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, stpRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]
    simp only [true_and]
end CertiFFI.Card.Rules.Release.Export.KitStp
