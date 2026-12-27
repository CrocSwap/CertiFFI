/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadUGpr
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostGpr
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1

/-!
# `Release.Export.KitLoadFrame`: the user-register frame of the kit loads (D1999; L3 frame twins)

The `PreservedV1` frame (`SvebM1b.UserKeptV1 = UserKept ∧ ExtraKept`, CardFrame rev 2) for the
kit's memory loads, as `SvebUserFrameV1.ldp_userV1R` for the offset pair:
- `KitLoad.loadU_userV1R`: every unsigned-offset single load (`Rn ≠ SP`) keeps `UserKeptV1`.
- `KitLdpPost.ldpPost_extraR`: every post-index load pair keeps `ExtraKept` (`FPCR`, `DIT`,
  `SSBS`, TLS);
- `KitLdpPost.ldpPost_userV1R`: with `Rn ≠ SP` it keeps `UserKeptV1`. With `Rn = SP` it writes
  `SP_EL0` (`ldpPost_gpr` gives the value), which `UserKept` fixes, so the card frames it
  separately.
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.KitLoad

/-- A relation that is reflexive and transitive survives the SPE tail (`speGPR` keeps every
user register: `refl` closes it). -/
theorem spe_keep' {P : Regs → Regs → Prop} {r q : Regs}
    (htr : ∀ {a b c : Regs}, P a b → P b c → P a c)
    (hspe : ∀ y, P y (IsaWitness.Forms.Impl.LdstKit.speGPR y)) (h : P r q) :
    P r (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q)
        := by
  split
  · exact htr h (hspe q)
  · exact h

/-- `loadRegs` keeps the user registers. -/
theorem userKept_loadRegs (Rt : BitVec 5) (v : BitVec 64) (r : Regs) :
    UserKept r (loadRegs Rt v r) :=
  spe_keep' (P := UserKept) userKept_trans (fun y => userKept_refl y) (userKept_writeX64 Rt v r)

/-- `loadRegs` keeps the five extra registers. -/
theorem extraKept_loadRegs (Rt : BitVec 5) (v : BitVec 64) (r : Regs) :
    ExtraKept r (loadRegs Rt v r) :=
  spe_keep' (P := ExtraKept) extraKept_trans (fun y => extraKept_refl y) (extraKept_writeX64 Rt v r)

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **`loadU_gpr`'s step keeps `UserKeptV1`**: the planned read keeps the registers, `loadRegs`
writes only `X[Rt]` (and the SPE tail), and the cycle end writes only `endFp`. -/
theorem loadU_userV1R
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
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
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
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    loadU_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf E see ks hc x hx dsz
      regsz sg Rn Rt off hE hRn hpure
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

end CertiFFI.Card.Rules.Release.Export.KitLoad

namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost

private theorem wx_fpcr (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).FPCR = q.FPCR := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem spe_fpcr (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q).FPCR = q.FPCR :=
  rfl

/-- `postRegs` keeps `FPCR`. -/
theorem postRegs_fpcr (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r).FPCR = r.FPCR := by
  unfold postRegs
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [spe_fpcr, wx_fpcr]
  · simp only [hR, ite_false]
    split <;> simp only [spe_fpcr, wx_fpcr]

private theorem wx_pstate (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).PSTATE = q.PSTATE := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem spe_pstate (q : Regs) :
    (IsaWitness.Forms.Impl.LdstKit.speGPR q).PSTATE = q.PSTATE :=
  rfl

/-- `postRegs` keeps `PSTATE`. -/
theorem postRegs_pstate (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r).PSTATE = r.PSTATE := by
  unfold postRegs
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [spe_pstate, wx_pstate]
  · simp only [hR, ite_false]
    split <;> simp only [spe_pstate, wx_pstate]

private theorem wx_bank (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).bank_BitVec_64 = q.bank_BitVec_64 := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem spe_bank (q : Regs) :
    (IsaWitness.Forms.Impl.LdstKit.speGPR q).bank_BitVec_64 = q.bank_BitVec_64 :=
  rfl

/-- `postRegs` keeps `bank_BitVec_64`. -/
theorem postRegs_bank (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r).bank_BitVec_64 = r.bank_BitVec_64 := by
  unfold postRegs
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [spe_bank, wx_bank]
  · simp only [hR, ite_false]
    split <;> simp only [spe_bank, wx_bank]

private theorem wx_z (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q)._Z = q._Z := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem spe_z (q : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR q)._Z = q._Z :=
  rfl

/-- `postRegs` keeps `_Z`. -/
theorem postRegs_z (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    (postRegs Rt Rt2 Rn a v r)._Z = r._Z := by
  unfold postRegs
  by_cases hR : Rn.toNat = 31
  · simp only [hR, ite_true]
    split <;> simp only [spe_z, wx_z]
  · simp only [hR, ite_false]
    split <;> simp only [spe_z, wx_z]

/-- `postRegs` keeps the five extra registers. -/
theorem extraKept_postRegs (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    ExtraKept r (postRegs Rt Rt2 Rn a v r) :=
  ⟨postRegs_fpcr .., by rw [postRegs_pstate], by rw [postRegs_pstate], by rw [postRegs_bank],
    by rw [postRegs_bank]⟩

/-- With `Rn ≠ SP`, `postRegs` keeps the user registers. -/
theorem userKept_postRegs (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) (hRn : Rn.toNat ≠ 31) :
    UserKept r (postRegs Rt Rt2 Rn a v r) := by
  have hp := postRegs_pstate Rt Rt2 Rn a v r
  refine ⟨?_, by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp],
    fun i => by rw [postRegs_z]⟩
  simp only [postRegs_sp, hRn, ↓reduceIte]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **`ldpPost_gpr`'s step keeps `ExtraKept`** (any base, `SP` included). -/
theorem ldpPost_extraR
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
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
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
    ExtraKept s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    ldpPost_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hwb hne hpure
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        rw [baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = s.regs.PSTATE := by rw [est] at hPs; exact hPs
  have hX1 : ExtraKept sExec.regs t1.regs := by rw [hPr, est]; exact extraKept_see _ _
  exact extraKept_trans (extraKept_of_prefix hp hPx) (extraKept_trans hX1 (extraKept_trans
    (extraKept_postRegs _ _ _ _ _ _) (extraKept_of_endAgree (fun l hl => ha l hl))))

/-- **`ldpPost_gpr`'s step with `Rn ≠ SP` keeps `UserKeptV1`.** -/
theorem ldpPost_userV1R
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
    (hRn : x.Rn.toNat ≠ 31)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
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
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    ldpPost_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hwb hne hpure
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        rw [baseVal_see]
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = s.regs.PSTATE := by rw [est] at hPs; exact hPs
  have hU1 : UserKept sExec.regs t1.regs := by rw [hPr, est]; exact userKept_see _ _
  have hX1 : ExtraKept sExec.regs t1.regs := by rw [hPr, est]; exact extraKept_see _ _
  exact ⟨userKept_cycle hp hs0 hcyc.2.2.2 (userKept_trans hU1 (userKept_trans
      (userKept_postRegs _ _ _ _ _ _ hRn) (userKept_of_endAgree (fun l hl => ha l hl)))),
    extraKept_trans (extraKept_of_prefix hp hPx) (extraKept_trans hX1 (extraKept_trans
      (extraKept_postRegs _ _ _ _ _ _) (extraKept_of_endAgree (fun l hl => ha l hl))))⟩

end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end
