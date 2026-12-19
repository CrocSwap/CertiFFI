/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Frame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRunP
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetBT
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Keeps
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.NextCode
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.NextAtW
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
/-!
# `Release.TwoRun.CalleeSummary.Push.Ret`: push's run with its return facts (D2309 C1)

`pushRunR`: `Push.Main.pushRun` from the call entry `s` with the trace invariant `MH` (`MP` and
`Step.Keeps` from the entry: configuration, fetchability and fetch-walk backing, carried by each
cycle's two hops). Every 19-cycle run returns (`FinR`) at `e.g0[30]` with `Inv e s 19`,
`QuietPend`, `BTYPE = 0` (`Step.ret_btype_K` at the `RET`), and `Resumes`: `BTypeNext = 0` and,
for the caller's word at `X30` (static, in the entry's EL0 views, fetch walks backed), a rebuild
`Start` with its `NextWordFacts` (`S3RebuildMem.s3RebuildFull`, `Step.nextWordFacts_atW`). The
return word's bytes are outside push's writes and carried by `Keeps` (`Ent.RetOk`: `X30`
4-aligned, low, `[X30, X30 + 4)` outside `Ent.foot`). Every shorter run ends at `e.pcAt m`.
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
open IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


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
open CertiFFI.Card.Rules.Release.Export.CardNoRetry CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- The caller's return address: 4-aligned, low, and its word outside push's writes. -/
def Ent.RetOk (e : Ent) : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55 ∧
    ∀ j < 4, ¬ e.foot (e.g0[30] + BitVec.ofNat 64 j)

omit I hI hCL hS4 hP hClean hDraws in
theorem Ent.RetOk.untagged {e : Ent} (h : e.RetOk) (j : Nat) (hj : j < 4) :
    KitMem.Untagged (e.g0[30] + BitVec.ofNat 64 j) := by
  obtain ⟨-, h2, -⟩ := h
  show _ < _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit I hI hCL hS4 hP hClean hDraws in
theorem Ent.RetOk.low {e : Ent} (h : e.RetOk) (j : Nat) (hj : j < 4) :
    (e.g0[30] + BitVec.ofNat 64 j).getLsbD 55 = false := by
  apply bit55_of_lt
  obtain ⟨-, h2, -⟩ := h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `MP` and what the hops keep from the entry `s0`. -/
def MH (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop :=
  MP e s0 k s ∧ Step.Keeps (seeReset s0) (seeReset s)

/-- What a 19-cycle run from the entry `s0` returns with. -/
def FinR (e : Ent) (s0 t : State) : Prop :=
  t.regs._PC = e.g0[30] ∧ Inv e s0 19 t ∧ QuietPend t.regs ∧ t.regs.PSTATE.BTYPE = 0#2 ∧
    Resumes real invF s0 t

omit hCL hS4 hP hClean hDraws in
theorem tinv_mh {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MH e s0) k s) : TInv I hI (real := real) invF
        words Site (MP e s0) k s :=
  ⟨h.1.1, h.2⟩

/-- The last step (`RET`). -/
theorem lastR (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s0 : State) (h00 : Inv e s0 0 s0)
    (s t : State) (hT : TInv I hI (real := real) invF words Site (MH e s0) 18 s) (hc : UserCycle
        real invF s t) : FinR e s0 t := by
  have hT' := (tinv_mp I hI (tinv_mh I hI hT)).2
  obtain ⟨hpc, hInv⟩ := hM18 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT' hc
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := hT.2.1
  have hend := kit_hend_of (w := words 18) H hcs hWR hRS hc.1
  have hbt := Step.ret_btype_K I hI hCL hS4 hP hClean hDraws H hc (words 18) hf
    (by decide +kernel) xRet enc_25 hsite.1 (hti_of_s3 hS4 H (words 18)) (by decide +kernel) hend
  refine ⟨hpc, hInv, hqAll I hI hCL hS4 hP hClean hDraws e s0 18 s t (by decide) hT' hc, hbt,
      next_btypeNext hc,
    fun e0 e1 e2 e3 hst hca hfb => ?_⟩
  have hg30 : s0.regs.gpr[30] = e.g0[30] := by rw [h00.gpr]; rfl
  rw [hg30] at hca hfb
  obtain ⟨c, acc', sF, B⟩ := start_of_ready I hI invF words Site 18 s hT.2.1
  have hav : FormAvoidsOkPL @scallPT userPcall invF
      CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid (words 18) :=
    havR I hI hCL hS4 hP hClean hDraws 18 (by decide)
  obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B hav hc
  have hK : Step.Keeps (seeReset s0) (seeReset t) :=
    hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))
  have hci : Step.CodeImg (seeReset t) e.g0[30] 4 (Step.img4 e0 e1 e2 e3) :=
    Step.CodeImg.keepK hK (fun i hi => by
      rw [hInv.view _ (hro.untagged i hi), h00.view _ (hro.untagged i hi),
        e.viewAt_out 19 (hro.2.2 i hi)]
      rfl) (Step.codeImg4 hca hfb)
  have hcfg : ∀ x, cfgAt (seeReset t) x = cfgAt (seeReset s) x := fun x => (h2.2 x).trans (h1.2 x)
  have hpcT : (seeReset t).regs._PC = e.g0[30] + BitVec.ofNat 64 0 := by
    rw [show (seeReset t).regs._PC = t.regs._PC from rfl, hpc]
    simp
  have hpcS : (seeReset s).regs._PC = e.pc0 + BitVec.ofNat 64 100 := by
    rw [show (seeReset s).regs._PC = s.regs._PC from rfl, hT.1.1.1, e.pcAt_lt (by decide)]; rfl
  have hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    rw [hpcT, hpcS, code_low e hok 100 (by decide)]
    exact hro.low 0 (by decide)
  obtain ⟨hcode, hdesc⟩ := Step.next_code hci hcfg (k := 0) (by decide) hpcT hrange
  have hal : t.regs._PC.toNat % 4 = 0 := by rw [hpc]; exact hro.1
  have N := Step.nextWordFacts_atW I hI invF words Site (fun _ _ h => h) 18 s t hT.2.1 hav hc hal
    hst hrange hcode hdesc
  exact ⟨CertiFFI.Card.Rules.Release.Export.S3RebuildMem.s3RebuildFull B hav hc N, N⟩

theorem hMH (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State) (hk : k + 1 < fastLen)
    (hpc : s.regs._PC = e.pcAt k) (hT : TInv I hI (real := real) invF words Site (MH e s0) k s)
        (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ MH e s0 (k + 1) t := by
  have h := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc (tinv_mp I hI (tinv_mh I hI
      hT)).2 hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hT.2.1
  obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B (havR I hI hCL hS4 hP hClean hDraws k (by omega)) hc
  exact ⟨h.1, ⟨h.1, h.2⟩,
    hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))⟩

/-- **Push's run with its return facts**, from the call entry `s`: some 19-cycle run returns,
every 19-cycle run returns (`FinR`), and every shorter run ends at `e.pcAt m`. -/
theorem pushRunR
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s) :
    (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR e s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR e s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t → t.regs._PC = e.pcAt m) := by
  have hret : e.g0[30].toNat < 2 ^ 55 := by have := hro.2.1; omega
  have h0' : TInv I hI (real := real) invF words Site (MH e s) 0 s := ⟨⟨h0.1, Step.Keeps.refl _⟩,
      h0.2⟩
  have hN : ∀ (k : Nat) (u t : State), k + 1 < fastLen → TInv I hI (real := real) invF words Site
      (MH e s) k u →
      UserCycle real invF u t → ∃ e0 e1 e2 e3 : BitVec 8,
        CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts invF (seeReset t) e0 e1 e2 e3 := fun k u t hk hT hc => by
    obtain ⟨hw, hcl, hcl0, h4⟩ := nextFacts k hk
    exact hN_at I hI hCL hS4 hP hClean hDraws e hok s k u t hk (tinv_mh I hI hT) hc (staticN k
        hk) hw hcl (e.pc0_al hok (by omega) h4) (code_low e hok _ (by omega))
        (code_low e hok _ (by omega))
  have hS : ∀ (k : Nat) (u t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < fastLen → TInv I hI (real := real) invF words Site (MH e s) k u → UserCycle real
          invF u t →
      Start real invF t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t) :=
    fun k u t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok hret s k u t c acc sF hk (tinv_mh I hI hT) hc B hbt
  have hq : ∀ k u t, k < fastLen → u.regs._PC = e.pcAt k → TInv I hI (real := real) invF words
      Site (MH e s) k u →
      UserCycle real invF u t → QuietPend t.regs :=
    fun k u t hk _ hT hc => hqAll I hI hCL hS4 hP hClean hDraws e s k u t hk (tinv_mp I hI
        (tinv_mh I hI hT)).2 hc
  have R := trace_user_run I hI invF words Site e.pcAt fastLen (by decide) (MH e s) (FinR e s)
    (fun k hk => harmAll I hI hS4 hcanon k hk) nonRaiser (fun k hk => havL I hI hCL hS4 hP hClean
        hDraws k hk) notEret
    hN hS (hMH I hI hCL hS4 hP hClean hDraws e hok s) hq
    (fun u t _ hT hc => lastR I hI hCL hS4 hP hClean hDraws e hok hro s h0.1.2 u t hT hc) s hpc h0'
  refine ⟨R.1, R.2, fun m hm t r => ?_⟩
  exact (trace_user_prefix I hI invF words Site e.pcAt fastLen (MH e s)
    (fun k hk => havL I hI hCL hS4 hP hClean hDraws k hk) notEret hN hS (hMH I hI hCL hS4 hP
        hClean hDraws e hok s) hq s hpc h0' m hm t r).1

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
