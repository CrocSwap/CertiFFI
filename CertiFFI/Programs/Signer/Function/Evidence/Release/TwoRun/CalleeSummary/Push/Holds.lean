/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Post
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.Summary
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Pie
/-!
# `Release.TwoRun.CalleeSummary.Push.Holds`: C1 holds (D2309)

`holds`: `Push.summary` meets `Holds`. `holds_run`: from `Hyp` (entry PC, `Pre`, the
cycle-start bundle, no pending interrupt), `Push.Ret.pushRunR` runs 19 cycles to the return
(`FinR`), which meets `Returns`
(`returns_of_fin`: `PushedX` by `pushedX_at`, the ABI, system and memory frames by `Push.Frame`)
and `Resumes`; every shorter run is at a visited PC (`Region`), and the entry is visited.
`entryFacts`: the entry word's `NextWordFacts` (code image, `static_0`, `Pre`'s `EntryFetch`) and
`Site 0` (`site_0`, `Step.siteStpPre_of_view`). `footprintWritable`: `Inv.wr` at the entry.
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

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push (summary)

omit I hI hCL hS4 hP hClean hDraws in
theorem pcAt0 (e : Ent) : e.pcAt 0 = e.pc0 := by
  rw [e.pcAt_lt (by decide)]; exact BitVec.add_zero _

omit hCL hS4 hP hClean hDraws in
/-- A fast-path return meets `Returns` and `Resumes`. -/
theorem returns_of_fin (e : Ent) (hok : e.Ok) {s t : State} (h0 : Inv e s 0 s)
    (hel : s.regs.PSTATE.EL = 0#2) (hf : FinR (real := real) e s t) :
    Returns (summary e.b) s t ∧ Resumes real invF s t := by
  obtain ⟨hpcT, h19, hqT, hbt, hres⟩ := hf
  have hg0 : s.regs.gpr = e.g0 := h0.gpr
  refine ⟨⟨?_, pushedX_at e hok h0 h19, abiFrame h0 h19 hel, sysFrame h19, ?_, hbt, hqT⟩, hres⟩
  · rw [hpcT, hg0]
  · intro x hx hF
    exact memFrame h0 h19 x hx (fun ⟨y, hy, ht⟩ => hF ⟨y, ⟨e, rfl, hok, h0, hy⟩, ht⟩)

/-- **C1's run clauses** (`Holds`' first three). -/
theorem holds_run (b : BitVec 64)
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
  have run : ∀ s, Hyp I hI real invF (summary b) s → ∃ e : Ent, e.b = b ∧ e.Ok ∧ Inv e s 0 s ∧
      s.regs.PSTATE.EL = 0#2 ∧
      (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR (real := real) e s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR (real := real) e s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t → t.regs._PC = e.pcAt m) := by
    rintro s ⟨hpc, ⟨-, hel, -, e, rfl, hok, hro, h0⟩, hR, hq, -⟩
    have hpc' : s.regs._PC = e.pcAt 0 := by rw [pcAt0]; exact hpc
    exact ⟨e, rfl, hok, h0, hel, pushRunR I hI hCL hS4 hP hClean hDraws hcanon e hok hro s hpc'
      ⟨⟨hpc', h0⟩, hR, hq⟩⟩
  refine ⟨fun s hH => ?_, fun s m t hH hm hrun => ?_, ⟨0, by decide, (BitVec.add_zero _).symm⟩⟩
  · obtain ⟨e, rfl, hok, h0, hel, ⟨t, hrun, hf⟩, -, -⟩ := run s hH
    exact ⟨t, hrun, returns_of_fin e hok h0 hel hf⟩
  · obtain ⟨e, rfl, hok, h0, hel, -, hall, hpcs⟩ := run s hH
    refine ⟨fun hlt => ⟨m, hlt, ?_⟩, fun heq => ?_⟩
    · rw [hpcs m hlt t hrun, e.pcAt_lt hlt]
    · subst heq
      exact returns_of_fin e hok h0 hel (hall t hrun)

omit hP hClean hDraws in
/-- The entry site (`stp x29, x30, [sp, #-32]!`). -/
theorem site_0 (e : Ent) (hok : e.Ok) (s : State) (hI : Inv e s 0 s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF s c acc (words 0) sF) (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset s) := by
  have := hok.spAl
  have := hok.spLo
  have hsp : (seeReset s).regs.SP_EL0 = e.sp := by
    show s.regs.SP_EL0 = _
    rw [hI.sp]; simp [Ent.spAt]
  have hva : KitLdpPost.baseVal xStp.Rn (seeReset s).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset xStp = e.sp - 32#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset xStp =
        0xffffffffffffffe0#64 := by decide +kernel
    rw [ho]
    show (seeReset s).regs.SP_EL0 + _ = _
    rw [hsp]
    bv_omega
  refine Step.siteStpPre_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 0) xStp B.H hbt
    hI.rdd (fun _ => ?_) (fun i hi => ?_) ?_ ?_
  · rw [hsp]; exact spA_of _ (by bv_omega)
  · rw [hva]
    exact hI.wr (e.sp - 32#64, 16) (by simp [Ent.stores]) i hi
  · rw [hva]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [hva]; bv_omega

omit hP hClean hDraws in
/-- **C1's entry facts**: the entry word's `NextWordFacts` (code image, `static_0`, `EntryFetch`)
and `Site 0` (`site_0`). -/
theorem entryFacts (b : BitVec 64) : EntryFacts real invF (summary b) := by
  rintro s hpc ⟨-, -, ⟨c, acc, hac, hin, hoa⟩, e, rfl, hok, -, h0⟩
  have hw : CodeFetchView.codeWord (img 0) (img 1) (img 2) (img 3) = word 0 := by
    decide +kernel
  refine ⟨⟨img 0, img 1, img 2, img 3, hw, ?_⟩,
    fun c acc sF B hbt => site_0 hCL hS4 e hok s h0 B hbt⟩
  obtain ⟨hcls, hl, hi, he, h3, hr, hn1, hn2⟩ := static_0
  rw [← hw] at hcls hl hi he h3 hr hn1 hn2
  obtain ⟨f, h1, h2⟩ := hcls
  have hpc' : (seeReset s).regs._PC = e.pc0 + BitVec.ofNat 64 0 := by
    show s.regs._PC = _; rw [hpc]; exact (BitVec.add_zero _).symm
  refine ⟨⟨c, acc, hac, hin, hoa⟩, ?_, ?_, ⟨f, h1, h2⟩, hl, hi, he, h3,
    fun f0 g a b => hr f0 g a b⟩
  · rw [hpc']; exact e.pc0_al hok (by decide) (by decide)
  · rw [hpc']; exact h0.code.codeAt (k := 0) (by decide)

omit hCL hS4 hP hClean hDraws in
/-- **C1's footprint is EL0-writable** (`Inv.wr` at the entry). -/
theorem footprintWritable (b : BitVec 64) : FootprintWritable I hI real invF (summary b) := by
  rintro s x - ⟨e, -, -, h0, hf⟩
  have hw : (el0Write? (seeReset s) x).isSome := by
    rcases hf with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact h0.wr (e.sp - 32#64, 16) (by simp [Ent.stores]) j hj
    · exact h0.wr (e.sp - 16#64, 8) (by simp [Ent.stores]) j hj
    · exact h0.wr (e.a + e.n + 24#64, 1) (by simp [Ent.stores]) j hj
    · exact h0.wr (e.a + 8#64, 8) (by simp [Ent.stores]) j hj
  have hs : el0Write? (seeReset s) x = el0Write? s x := by
    simp only [el0Write?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]; rfl
  rw [hs] at hw
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hw
  exact ⟨w.1, by simp [IsaWitness.Std.Leak.el0WritePA?, hw']⟩

/-- **C1 holds** (D2309, base-parametric D2440): `Push.summary b` meets the callee contract at
every 4 KiB-aligned load base `b` that keeps the image low (`PieHolds`). -/
theorem holds
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) :
    Pie.PieHolds I hI real invF summary hiPush := fun b _ _ =>
  let ⟨h1, h2, h3⟩ := holds_run I hI hCL hS4 hP hClean hDraws b hcanon
  ⟨h1, h2, h3, entryFacts hCL hS4 b, footprintWritable I hI b⟩

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
