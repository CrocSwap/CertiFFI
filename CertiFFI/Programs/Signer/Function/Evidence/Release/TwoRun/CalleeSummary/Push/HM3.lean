/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Cases
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Flags
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.GAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceNext
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid0
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRun
public import CertiFFI.Card.Rules.Release.Export.KitLoadVal
/-!
# `Release.TwoRun.CalleeSummary.Push.HM3`: the trace invariant's store steps (D2309 C1)

`hM` of `TraceRun.trace_user_run` at the single stores: step 1 (`str x19, [sp, #16]`),
step 14 (`strb w19, [x9, #24]`, the pushed byte) and step 15 (`str x8, [x0, #8]`, the new size).
Each comes from `Step.storeStepB`: the stored bytes read back, the rest of the view is kept, and
`Inv.next` takes the view to `Ent.stepV`'s write.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


theorem dbytes64 : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
theorem dbytes8 : IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1 := by decide

/-- A width cast between equal widths is `BitVec.cast` (C9: via the exported `castWidth_same`). -/
theorem cwE {n m : Nat} (h : n = m) (x : BitVec n) :
    Sail.BitVec.castWidth (m := m) x = x.cast h := by
  subst h; rw [CertiFFI.Card.Rules.Release.Export.KitLoad.castWidth_same]; rfl

/-- Bytes of a 64-bit store. -/
theorem sd64 (r : Regs) (Rt : BitVec 5) (hRt : Rt.toNat < 31) (j : Nat) :
    (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes 64 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r)).extractLsb' (8 * j) 8 =
      Ent.le (r.gpr[Rt.toNat]'hRt) j := by
  have h31 : Rt.toNat ≠ 31 := by omega
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, cwE, dbytes64, h31, hRt]
  rfl

section HM
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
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
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **A single store of the trace invariant.** -/
theorem hM_st (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hsl : ∀ u, Site k u → siteStoreUB (words k) see dsz Rn off u)
    (va : BitVec 64) (fb : Nat → BitVec 8) (hva : KitStore.storeVAB Rn off s.regs = va)
    (hmem : (va, IsaWitness.Forms.Impl.LdstKit.dbytes dsz) ∈ e.stores)
    (hn : IsaWitness.Forms.Impl.LdstKit.dbytes dsz ≤ 2 ^ 64)
    (hbytes : ∀ j < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)).extractLsb' (8 * j) 8 = fb j)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q =
      Ent.wr (e.viewAt k) va (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) fb q)
    (hls : k + 1 = 7 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 t.regs.PSTATE = true)
    (heq : k + 1 = 10 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 t.regs.PSTATE = true) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  subst hva
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  obtain ⟨hpc, hgt, hkV, hfr, hrb⟩ := Step.storeStepB I hI invF words Site hCL hS4 hP hClean
    hDraws k D hdata hcf E see ks hc x hx dsz Rn Rt off hE hsl s t hR hcyc hInv.rdd
    (hInv.wna _ hmem) hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 (fun q hq => ?_)
    (fun q hq hnf => by rw [hfr q hq (hnf _ hmem), Step.el0ReadByte_seeReset]) hls heq⟩
  rw [hview]
  unfold Ent.wr
  by_cases h :
      (q - KitStore.storeVAB Rn off s.regs).toNat < IsaWitness.Forms.Impl.LdstKit.dbytes dsz
  · simp only [h, ↓reduceIte]
    have hq' : q = KitStore.storeVAB Rn off s.regs +
        BitVec.ofNat 64 (q - KitStore.storeVAB Rn off s.regs).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    conv => lhs; rw [hq']
    rw [hrb _ h, hbytes _ h]
  · simp only [h, ↓reduceIte]
    rw [hfr q hq.low
      (fun hf => h ((Ent.lt_iff_inFoot hn).mpr (e.inFootX_of_inFoot hok hmem hq hf))),
      hInv.view q hq]

/-- **Trace step 1** (`str x19, [sp, #16]`). -/
theorem hM1 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_str
  have := hok.spLo
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 1 hInv hR hav_1 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc xStrX19
    enc_1 64 31#5 19#5 16#64 prog_1 (fun u h => h) (e.sp - 16#64) (Ent.le e.g0[19]) ?_
    (by rw [dbytes64]; simp [Ent.stores]) (by rw [dbytes64]; decide) ?_ rfl rfl
    (fun q => by rw [dbytes64]; rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · show s.regs.SP_EL0 + 16#64 = _
    rw [hInv.sp]
    show e.sp - 32#64 + 16#64 = _
    bv_omega
  · intro j _
    rw [sd64 s.regs 19#5 (by decide) j]
    congr 1
    show s.regs.gpr[19] = _
    rw [hInv.gpr]
    rfl

/-- **Trace step 14** (`strb w19, [x9, #24]`): the pushed byte. -/
theorem hM14 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 14 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 15 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_strb
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 14 hInv hR hav_21 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrbImmU.data rfl (by decide +kernel) _ _ ks hc xStrb
    enc_21 8 9#5 19#5 24#64 prog_21 (fun u h => h) (e.a + e.n + 24#64) (Ent.le e.g0[1]) ?_
    (by rw [dbytes8]; simp [Ent.stores]) (by rw [dbytes8]; decide) ?_ rfl rfl
    (fun q => by rw [dbytes8]; rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[9] + 24#64 = _
    rw [hInv.gpr, e.g14_9]
  · intro j hj
    rw [dbytes8] at hj
    obtain rfl : j = 0 := by omega
    have hg19 : s.regs.gpr[19] = (e.g0[1].setWidth 32).setWidth 64 := by
      rw [hInv.gpr]; exact e.g14_19
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, cwE, dbytes8]
    show BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 8 s.regs.gpr[19]) = _
    rw [hg19]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : i < 64 := by omega
    have h2 : i < 32 := by omega
    simp [hi, h1, h2]

/-- **Trace step 15** (`str x8, [x0, #8]`): the new size. -/
theorem hM15 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 15 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 16 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_str
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 15 hInv hR hav_22 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc xStrX8
    enc_22 64 0#5 8#5 8#64 prog_22 (fun u h => h) (e.a + 8#64) (Ent.le (e.n + 1#64)) ?_
    (by rw [dbytes64]; simp [Ent.stores]) (by rw [dbytes64]; decide) ?_ rfl rfl
    (fun q => by rw [dbytes64]; rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 8#64 = _
    rw [hInv.gpr, e.g15_0]
  · intro j _
    rw [sd64 s.regs 8#5 (by decide) j]
    congr 1
    show s.regs.gpr[8] = _
    rw [hInv.gpr, e.g15_8]

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
