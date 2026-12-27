/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStpGpr
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitStoreFrame`: the card frame across the stores (Doug D1999; kit L3)

The `UserKeptV1` twins of the store lemmas (as `KitBranchFrame` for the branches): under the
`_mem` lemmas' hypotheses at `InstrFrame.endFp`, from EL0, a single unsigned-offset store
(`storeU_userV1_K`), `stp` with a signed offset (`stpOff_userV1_K`) and `stp` pre-index with a
real base (`stpPre_userV1_K`) keep `SP_EL0`, EL, NZCV, the low 128 bits of every `Z` register,
`FPCR`, `PSTATE.DIT`, `PSTATE.SSBS`, `TPIDR_EL0` and `TPIDRRO_EL0`. `stp …, [sp, #imm]!`
(`stpPre_sp_K`) keeps them all but `SP_EL0`, which becomes `SP_EL0 + imm` (reviewer-3: `ExtraKept`
plus an explicit `SP`). The stores write registers only by the `SEE` reset, the base writeback
and the SPE tail; the write call keeps every register (`PlannedWritePost`).
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitBranch
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
set_option autoImplicit false

/-- The SPE tail keeps `UserKeptV1`. -/
theorem speGPR_userV1 (r : Regs) : UserKeptV1 r (IsaWitness.Forms.Impl.LdstKit.speGPR r) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `storeRegs` (the single store's SPE tail) keeps `UserKeptV1`. -/
theorem storeRegs_userV1 (r : Regs) : UserKeptV1 r (storeRegs r) := by
  unfold storeRegs
  split
  · exact speGPR_userV1 r
  · exact userKeptV1_refl r

/-- `stpRegs` keeps `PSTATE`, the vector file and `ExtraKept`. -/
theorem stpRegs_keep (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs) :
    (stpRegs Rn wb a r).PSTATE = r.PSTATE ∧ (stpRegs Rn wb a r)._Z = r._Z ∧
      ExtraKept r (stpRegs Rn wb a r) := by
  unfold stpRegs IsaWitness.Forms.Impl.LdstKit.speGPR
    IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `stpRegs` without an `SP` writeback keeps `UserKeptV1`. -/
theorem stpRegs_userV1 (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs)
    (h : ¬(wb = true ∧ Rn.toNat = 31)) : UserKeptV1 r (stpRegs Rn wb a r) := by
  obtain ⟨kP, kZ, kX⟩ := stpRegs_keep Rn wb a r
  refine ⟨⟨by rw [stpRegs_sp]; simp only [h, ↓reduceIte], by rw [kP], by rw [kP], by rw [kP],
    by rw [kP], by rw [kP], fun i => by rw [kZ]⟩, kX⟩


/-- A cycle from `s` (EL0) whose executing state `sE` has `s`'s user projection and `PSTATE`, whose
instruction keeps `PSTATE`, the vector file and `ExtraKept` from `sE` to `sM`, and whose end agrees
with `t` outside `endFp`, keeps `UserKeptV1` from `s` to `t` up to `SP_EL0`. -/
theorem userKeptV1_spCycle {s sE sM t : State} (hp : projRegs sE = projRegs s)
    (hP : sE.regs.PSTATE = s.regs.PSTATE) (hs0 : s.regs.PSTATE.EL = 0#2)
    (hmP : sM.regs.PSTATE = sE.regs.PSTATE) (hmZ : sM.regs._Z = sE.regs._Z)
    (hmX : ExtraKept sE.regs sM.regs)
    (hend : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
      Agree [l] sM.regs t.regs) :
    UserKeptV1 s.regs { t.regs with SP_EL0 := s.regs.SP_EL0 } := by
  have a := userKept_of_proj hp hs0 (by rw [hP]; exact hs0)
  have c := userKept_of_endAgree hend
  have hx : ExtraKept s.regs t.regs :=
    extraKept_trans (extraKept_of_prefix hp hP) (extraKept_trans hmX (extraKept_of_endAgree hend))
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩, hx⟩
  · exact c.2.1.trans ((congrArg (·.EL) hmP).trans a.2.1)
  · exact c.2.2.1.trans ((congrArg (·.N) hmP).trans a.2.2.1)
  · exact c.2.2.2.1.trans ((congrArg (·.Z) hmP).trans a.2.2.2.1)
  · exact c.2.2.2.2.1.trans ((congrArg (·.C) hmP).trans a.2.2.2.2.1)
  · exact c.2.2.2.2.2.1.trans ((congrArg (·.V) hmP).trans a.2.2.2.2.2.1)
  · exact (c.2.2.2.2.2.2 i).trans (by rw [hmZ]; exact a.2.2.2.2.2.2 i)

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **A single unsigned-offset store keeps the card frame** (`UserKeptV1`; `storeU_mem`'s
hypotheses at `InstrFrame.endFp`, from EL0): no writeback, and the store writes only memory and the
SPE sample registers. -/
theorem storeU_userV1_K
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
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (storeVA Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, sMid, ⟨_, _, hre⟩, hp, est, -, hpost, -, hmr, -, ha⟩ :=
    storeU_mem I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx dsz Rn Rt
      off hE hRn hpure hready InstrFrame.endFp hend
  refine CertiFFI.Card.Rules.Release.Export.KitBranch.userKeptV1_cycle hp (reach_regs hS4 H hre).2.2 hs0
    ?_ ha
  rw [hmr, hpost.1, est]
  exact userKeptV1_trans ⟨userKept_see see _, extraKept_see see _⟩ (storeRegs_userV1 _)

/-- **`stp` (signed offset) keeps the card frame** (`UserKeptV1`; `stpOff_mem`'s hypotheses at
`InstrFrame.endFp`, from EL0). -/
theorem stpOff_userV1_K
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
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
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
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, sMid, ⟨_, _, hre⟩, hp, est, -, hpost, -, hmr, -, ha⟩ :=
    stpOff_mem I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure hready
      InstrFrame.endFp hend
  refine CertiFFI.Card.Rules.Release.Export.KitBranch.userKeptV1_cycle hp (reach_regs hS4 H hre).2.2 hs0
    ?_ ha
  rw [hmr, hpost.1, est]
  exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩
    (stpRegs_userV1 _ _ _ _ (by simp))

/-- **`stp` pre-index with a real base keeps the card frame** (`UserKeptV1`; `stpPre_mem`'s
hypotheses at `InstrFrame.endFp`, from EL0, `Rn ≠ 31`: the writeback goes to `X[Rn]`). -/
theorem stpPre_userV1_K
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
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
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
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, sMid, ⟨_, _, hre⟩, hp, est, -, hpost, -, hmr, -, ha⟩ :=
    stpPre_mem I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure hready
      InstrFrame.endFp hend
  refine CertiFFI.Card.Rules.Release.Export.KitBranch.userKeptV1_cycle hp (reach_regs hS4 H hre).2.2 hs0
    ?_ ha
  rw [hmr, hpost.1, est]
  exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩
    (stpRegs_userV1 _ _ _ _ (by simp [hRn]))

/-- **`stp …, [sp, #imm]!` keeps the card frame but `SP_EL0`, which it writes explicitly**
(`stpPre_mem`'s hypotheses at `InstrFrame.endFp`, from EL0, `Rn = 31`): `UserKeptV1` holds up to
`SP_EL0`, and `t`'s `SP_EL0` is `s`'s plus the offset. -/
theorem stpPre_sp_K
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
    (hRn : x.Rn.toNat = 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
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
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs { t.regs with SP_EL0 := s.regs.SP_EL0 } ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 + Forms.LoadStore.StpPre.offset x := by
  obtain ⟨sExec, st, t1, sMid, ⟨_, _, hre⟩, hp, est, -, hpost, -, hmr, -, ha⟩ :=
    stpPre_mem I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure hready
      InstrFrame.endFp hend
  have hsp : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hr : sMid.regs = stpRegs x.Rn true (baseVal x.Rn
      (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
        Forms.LoadStore.StpPre.offset x)
      (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) := by
    rw [hmr, hpost.1, est]
  obtain ⟨kP, kZ, kX⟩ := stpRegs_keep x.Rn true (baseVal x.Rn
      (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
        Forms.LoadStore.StpPre.offset x)
      (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs)
  refine ⟨userKeptV1_spCycle hp (reach_regs hS4 H hre).2.2 hs0 (by rw [hr, kP]; rfl)
    (by rw [hr, kZ]; rfl) (by rw [hr]; exact extraKept_trans (extraKept_see _ _) kX) ha, ?_⟩
  rw [(userKept_of_endAgree ha).1, hr, stpRegs_sp, baseVal_see]
  simp only [hRn, and_self, ite_true]
  unfold baseVal
  simp only [hRn, ite_true, hsp]

end CertiFFI.Card.Rules.Release.Export.KitStp
