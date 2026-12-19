/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Run
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Summary
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Pie

/-!
# `DecRefV2.Holds`: `CalleeSummary.Holds` and `Pie.PieHolds` for `lean_dec_ref_cold` + `mi_free` (D2617 K3)

Proves `holds` (`CalleeSummary.Holds` for `DecRefV2.summary b` at any base `b`) and `pieHolds`
(`Pie.PieHolds` at every 4 KiB-aligned base `b` with `b + mapLimit ≤ 2^55`) on pinned image
`d69f2a75`. Zero tracked image literals; `RunTrust.lean` and its consumers are untouched.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open Push (invF)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## 1. Callee-saved GPR restoration (`x19..x30`) and ABI / Sys / Mem frames -/

private theorem stepG_untouched_hi (e : Ent) (v : Vector (BitVec 64) 31) (k i : Nat)
    (hi1 : 25 ≤ i) (hi2 : i ≤ 28) : (e.stepG k v)[i]'(by omega) = v[i]'(by omega) := by
  have hi : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    (unfold Ent.stepG; split <;> simp)

private theorem gAt_hi_25_28 (e : Ent) (i : Nat) (hi1 : 25 ≤ i) (hi2 : i ≤ 28) :
    ∀ k, (e.gAt k)[i]'(by omega) = e.g0[i]'(by omega)
  | 0 => rfl
  | k + 1 => by
    rw [Ent.gAt.eq_2, stepG_untouched_hi e (e.gAt k) k i hi1 hi2]
    exact gAt_hi_25_28 e i hi1 hi2 k

theorem g46_hi (e : Ent) (i : Nat) (h19 : 19 ≤ i) (h31 : i < 31) :
    (e.gAt fastLen)[i]'(by omega) = e.g0[i]'(by omega) := by
  have hi : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
      (25 ≤ i ∧ i ≤ 28) ∨ i = 29 ∨ i = 30 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | rfl | rfl
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 (e.stepG 43 (e.stepG 42 (e.stepG 41 v)))))[19] = e.g0[19] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 41)
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 (e.stepG 43 (e.stepG 42 (e.stepG 41 v)))))[20] = e.g0[20] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 41)
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 (e.stepG 43 (e.stepG 42 v))))[21] = e.g0[21] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 42)
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 (e.stepG 43 (e.stepG 42 v))))[22] = e.g0[22] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 42)
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 (e.stepG 43 v)))[23] = e.g0[23] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 43)
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 (e.stepG 43 v)))[24] = e.g0[24] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 43)
  · exact gAt_hi_25_28 e i h1 h2 fastLen
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 v))[29] = e.g0[29] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 44)
  · have hs : ∀ v, (e.stepG 45 (e.stepG 44 v))[30] = e.g0[30] :=
      fun v => by simp [Ent.stepG]
    rw [show fastLen = 46 from rfl, Ent.gAt.eq_2, Ent.gAt.eq_2]
    exact hs (e.gAt 44)

theorem memFrame [IsaWitness.ModelIface.Step.StepFacts] {e : Ent} {s t : State} (_h0 : Inv e s 0 s) (h46 : Inv e s fastLen t) :
    KitMem.OwnWritesView s t (KitMem.TagClosed e.foot) := by
  intro x hx hf
  rw [← SeeResetView.el0ReadByte?_seeReset t, ← SeeResetView.el0ReadByte?_seeReset s]
  refine h46.fr x hx (fun r hr hin => hf ?_)
  obtain ⟨j, hj, htag⟩ := hin
  exact ⟨r.1 + BitVec.ofNat 64 j, ⟨r, hr, j, hj, rfl⟩, htag⟩

theorem sysFrame {e : Ent} {s t : State} (h46 : Inv e s fastLen t) : SysFrame s t := h46.sys

theorem abiFrame {e : Ent} {s t : State} (h0 : Inv e s 0 s) (h46 : Inv e s fastLen t)
    (hel : s.regs.PSTATE.EL = 0#2) : AbiFrame s t := by
  refine ⟨fun i hi h19i => ?_, ?_, ?_⟩
  · rw [h46.gpr, h0.gpr, g46_hi e i h19i hi]
    rfl
  · rw [h46.sp, h0.sp]
    simp [Ent.spAt, fastLen]
  · have h := congrArg (fun q : Regs => q.PSTATE.EL)
      (h46.sys (Loc.pstate .EL) (by simp [sysLocs, S3RebuildCfg.rebuildLocs, S3RebuildCfg.rLocs]))
    simp only [Loc.copy] at h
    exact h.symm.trans hel

/-! ## 2. `CalleeSummary.Holds` and `Pie.PieHolds` -/

section Holds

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

omit I hI hCL hS4 hP hClean hDraws in
theorem pcAt0 (e : Ent) : e.pcAt 0 = e.b + decEntry := by
  simp [Ent.pcAt, fastLen, idx, pcOf]

omit hCL hS4 hP hClean hDraws in
/-- A 46-step Local fast-path return (`FinR`) satisfies `Returns` and `Resumes`. -/
theorem returns_of_fin (e : Ent) (hok : e.Ok) (hro : e.RetOk) {s t : State} (h0 : Inv e s 0 s)
    (hel : s.regs.PSTATE.EL = 0#2) (hf : FinR (real := real) e s t) :
    Returns (summary e.b) s t ∧ Resumes real invF s t := by
  obtain ⟨hpcT, h46, hqT, hbt, hres⟩ := hf
  have hg0 : s.regs.gpr = e.g0 := h0.gpr
  refine ⟨⟨?_, post_of_inv46 rfl hok hro h0 h46, abiFrame h0 h46 hel, sysFrame h46, ?_, hbt, hqT⟩,
    hres⟩
  · rw [hpcT, hg0]
  · intro x hx hF
    exact memFrame h0 h46 x hx (fun ⟨y, hy, ht⟩ => hF ⟨y, ⟨e, rfl, hok, hro, h0, hy⟩, ht⟩)

/-- Run clauses of `CalleeSummary.Holds` for `DecRefV2.summary b`. -/
theorem holds_run
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    (b : BitVec 64)
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) :
    (∀ s, Hyp I hI real invF (summary b) s →
      ∃ t, RunG (UserCycle real invF) ((summary b).fuel s) s t ∧ Returns (summary b) s t ∧
        Resumes real invF s t) ∧
    (∀ s m t, Hyp I hI real invF (summary b) s → m ≤ (summary b).fuel s →
      RunG (UserCycle real invF) m s t →
      (m < (summary b).fuel s → (summary b).Region t.regs._PC) ∧
      (m = (summary b).fuel s → Returns (summary b) s t ∧ Resumes real invF s t)) ∧
    (summary b).Region (summary b).entry := by
  have run : ∀ s, Hyp I hI real invF (summary b) s →
      ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s ∧ s.regs.PSTATE.EL = 0#2 ∧
      (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR (real := real) e s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR (real := real) e s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t → t.regs._PC = e.pcAt m) := by
    rintro s ⟨hpc, ⟨hel, -, e, rfl, hok, hro, h0⟩, hR, hq, -⟩
    have hpc' : s.regs._PC = e.pcAt 0 := by rw [pcAt0]; exact hpc
    exact ⟨e, rfl, hok, hro, h0, hel,
      decRefRunR I hI hCL hS4 hP hClean hDraws hcanon e hok hro s hpc' ⟨⟨hpc', h0⟩, hR, hq⟩⟩
  refine ⟨fun s hH => ?_, fun s m t hH hm hrun => ?_, entry_mem_region b⟩
  · obtain ⟨e, rfl, hok, hro, h0, hel, ⟨t, hrun, hf⟩, -, -⟩ := run s hH
    exact ⟨t, hrun, returns_of_fin e hok hro h0 hel hf⟩
  · obtain ⟨e, rfl, hok, hro, h0, hel, -, hall, hpcs⟩ := run s hH
    refine ⟨fun hlt => ⟨m, hlt, ?_⟩, fun heq => ?_⟩
    · have hlt' : m < fastLen := hlt
      rw [hpcs m hlt' t hrun]
      simp [Ent.pcAt, hlt']
    · subst heq
      exact returns_of_fin e hok hro h0 hel (hall t hrun)

omit hP hClean hDraws in
/-- Entry facts for `DecRefV2.summary b`: `NextWordFacts` at `b + decEntry` and `Site 0`. -/
theorem entryFacts (b : BitVec 64) : EntryFacts real invF (summary b) := by
  rintro s hpc ⟨-, ⟨c, acc, hac, hin, hoa⟩, e, rfl, hok, -, h0⟩
  obtain ⟨e0, e1, e2, e3, hw, hcode, -, -, hal⟩ := pcAt_code hok h0 0 (by decide)
  have hpc0 : (seeReset s).regs._PC = e.pcAt 0 := by
    change s.regs._PC = e.pcAt 0; rw [hpc, pcAt0]; rfl
  refine ⟨⟨e0, e1, e2, e3, hw, ?_⟩,
    fun c acc sF B hbt => site_0 hCL hS4 e hok s s h0 B hbt⟩
  obtain ⟨hcls, hl, hi, he, h3, hr, hn1, hn2⟩ := static_all 0 (by decide)
  rw [← hw] at hcls hl hi he h3 hr hn1 hn2
  obtain ⟨f, h1, h2⟩ := hcls
  refine ⟨⟨c, acc, hac, hin, hoa⟩, ?_, ?_, ⟨f, h1, h2⟩, hl, hi, he, h3,
    fun f0 g a b => hr f0 g a b⟩
  · rw [hpc0]; exact hal
  · rw [hpc0]; exact hcode

omit hCL hS4 hP hClean hDraws in
/-- Every byte in `Footprint b` is EL0-writable at entry (`Inv.wr`). -/
theorem footprintWritable (b : BitVec 64) : FootprintWritable I hI real invF (summary b) := by
  rintro s x - ⟨e, -, -, -, h0, r, hr, j, hj, rfl⟩
  have hw : (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 j)).isSome := h0.wr r hr j hj
  have hs : el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 j) =
      el0Write? s (r.1 + BitVec.ofNat 64 j) := by
    simp only [el0Write?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]; rfl
  rw [hs] at hw
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hw
  exact ⟨w.1, by simp [IsaWitness.Std.Leak.el0WritePA?, hw']⟩

/-- **`DecRefV2.summary b` meets `CalleeSummary.Holds`** at any load base `b`. -/
theorem holds
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    (b : BitVec 64)
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) :
    Holds I hI real invF (summary b) :=
  let ⟨h1, h2, h3⟩ := holds_run I hI hCL hS4 hP hClean hDraws b hcanon
  ⟨h1, h2, h3, entryFacts hCL hS4 b, footprintWritable I hI b⟩

/-- **`DecRefV2.summary` meets `Pie.PieHolds`** at every 4 KiB-aligned base `b` keeping
`[b, b + mapLimit)` low (`d69f2a75`). -/
theorem pieHolds
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) :
    Pie.PieHolds I hI real invF summary mapLimit :=
  fun b _ _ => holds I hI hCL hS4 hP hClean hDraws b hcanon

end Holds

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
