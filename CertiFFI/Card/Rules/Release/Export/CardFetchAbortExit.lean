/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.Memory.Internal.MpamEL0

public import CertiFFI.Card.Rules.Release.Export.CardFetchAbort
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.S3InterruptMain
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.VectorBits81
public import CertiFFI.Card.Execution.Release.Export.SveEsr
public import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.UserEndFrame
public import IsaWitness.Release.Export.SvcCycle
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import CertiFFI.Card.Execution.Cycle.Export.MemFetchProj

/-!
# IsaWitness.Release.Export.CardFetchAbortExit

D2376 V2f-2b-1: the exit facts of a card cycle that takes the instruction abort of its fetch
(`CardFetchAbort.el_ne0_fetchAbort`'s abort arm), at the cycle-end state `s'`: the target level
`el` (1, 2 or 3), `ELR_ELx = ` the faulting PC, the entry PC's bits [8:7] are `0` (a synchronous
vector slot, offset `0`), and `HCR_EL2` is the cycle start's. From the observed entry receipt
(`Iesb.takeException_observed` at the entry `fetchFault_at` gives), carried across `userEnd` by
`SveV1.takenBank`.
-/

@[expose] public noncomputable section

open CertiFFI.Card.Execution.Release.Export.FetchFaultAt
open CertiFFI.Card.Rules.Release.Export.CardFetchAbort
open IsaWitness.Release.Export.SvcCycle
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions

namespace CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit

open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Release
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.S3Fetch

/-- An observed entry at vector offset `0` lands on a synchronous slot: PC bits [8:7] are `0`. -/
theorem receiptBits0 {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {sub : SubFootprints} (receipt : Iesb.Receipt sub el rec ret 0 s t) :
    t.regs._PC.extractLsb' 7 2 = 0#2 := by
  obtain ⟨q, _, read, _, _, _, pc, _⟩ := receipt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨u, run, _⟩, _⟩ := read
  rw [pc, IsaWitness.Std.Exception.branchBits81 run]
  unfold vectorAddr
  rw [BitVec.setWidth_eq, BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  unfold vectorOffset
  split <;> split <;> rfl

/-- `HCR_EL2` is outside a restored footprint that does not overlap it. -/
theorem hcr_of_restore {fp : Footprint} {a b : Regs} (hr : Footprint.restore fp a b = a)
    (h : ∀ w ∈ fp, w.overlaps (.bBitVec_64 .HCR_EL2) = false) :
    Register.HCR_EL2.get b = Register.HCR_EL2.get a := by
  have hA := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h
  have h := hA (.bBitVec_64 .HCR_EL2) (List.mem_singleton_self _)
  exact (congrArg Register.HCR_EL2.get h.symm).trans rfl

/-- `PSTATE.BTYPE`, `PSTATE.nRW` and `FeatureImpl` are outside a restored footprint that does not
overlap them. -/
private theorem psr_of_restore {fp : Footprint} {a b : Regs} (hr : Footprint.restore fp a b = a)
    (h1 : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false)
    (h2 : ∀ w ∈ fp, w.overlaps (.pstate .nRW) = false)
    (h3 : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false) :
    b.PSTATE.BTYPE = a.PSTATE.BTYPE ∧ b.PSTATE.nRW = a.PSTATE.nRW ∧
      b.FeatureImpl = a.FeatureImpl := by
  have A1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h1
  have A2 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h2
  have A3 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h3
  have e1 := (A1 _ (List.mem_singleton_self _)).symm
  have e2 := (A2 _ (List.mem_singleton_self _)).symm
  have e3 := (A3 _ (List.mem_singleton_self _)).symm
  exact ⟨(congrArg (fun r : Regs => r.PSTATE.BTYPE) e1).trans rfl,
    (congrArg (fun r : Regs => r.PSTATE.nRW) e2).trans rfl,
    (congrArg Regs.FeatureImpl e3).trans rfl⟩

/-- `SCR_EL3` and `SCR` are outside a restored footprint that does not overlap them. -/
private theorem scr_of_restore {fp : Footprint} {a b : Regs} (hr : Footprint.restore fp a b = a)
    (h3 : ∀ w ∈ fp, w.overlaps (.bBitVec_64 .SCR_EL3) = false)
    (h1 : ∀ w ∈ fp, w.overlaps (.bBitVec_32 .SCR) = false) :
    Register.SCR_EL3.get b = Register.SCR_EL3.get a ∧ Register.SCR.get b = Register.SCR.get a := by
  have A3 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h3
  have A1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h1
  exact ⟨(congrArg Register.SCR_EL3.get (A3 _ (List.mem_singleton_self _)).symm).trans rfl,
    (congrArg Register.SCR.get (A1 _ (List.mem_singleton_self _)).symm).trans rfl⟩

/-- `EL2Enabled`'s value (no AArch32 above EL0) reads only `FeatureImpl` and `SCR_EL3`. -/
theorem el2En_congr [IsaWitness.ModelIface.ModelFacts.ForArch] {a b : State}
    (h32 : IsaWitness.Std.Regime.noAArch32Above b.regs)
    (h64 : featureAt b.regs .FEAT_AA64EL0 = true)
    (hf : a.regs.FeatureImpl = b.regs.FeatureImpl)
    (h3 : Register.SCR_EL3.get a.regs = Register.SCR_EL3.get b.regs) :
    (IsaWitness.Std.Regime.el2Enabled a).1 = (IsaWitness.Std.Regime.el2Enabled b).1 := by
  have val : ∀ v : State, IsaWitness.Std.Regime.noAArch32Above v.regs →
      featureAt v.regs .FEAT_AA64EL0 = true →
      (IsaWitness.Std.Regime.el2Enabled v).1 = SimdAccess.el2At v.regs := fun v g32 g64 => by
    have e1 := IsaWitness.Std.Mem.el2_run v.regs g32 g64 v rfl
    have e2 := IsaWitness.Std.Regime.el2Enabled_run v
    rw [e1] at e2
    exact (EStateM.Result.ok.inj e2).1.symm
  have f32 : IsaWitness.Std.Regime.noAArch32Above a.regs := by
    unfold IsaWitness.Std.Regime.noAArch32Above featureAt at *; rw [hf]; exact h32
  have f64 : featureAt a.regs .FEAT_AA64EL0 = true := by unfold featureAt at *; rw [hf]; exact h64
  rw [val a f32 f64, val b h32 h64]
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hf, h3]

/-- One location outside a restored footprint agrees. -/
private theorem agree1 {fp : Footprint} {a b : Regs} (hr : Footprint.restore fp a b = a) (l : Loc)
    (h : ∀ w ∈ fp, w.overlaps l = false) : Agree [l] a b :=
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore hr h

section card

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts] [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **D2376 V2f-2b-1/2b-2.** On the abort arm of `CardFetchAbort.el_ne0_fetchAbort`, the
cycle-end state `s'` is at the entry level `el ∈ {1, 2}` (never EL3: the routed `abortTarget` of
a stage-1 fault, EL2 exactly when EL2 is enabled at the entry and `HCR_EL2.TGE` is set; the
last conjunct states that level at the cycle start `u`: `EL2Enabled` reads only `FeatureImpl`,
`SCR_EL3` (no AArch32 above EL0), both kept from `u` to the entry), holds
`ELR_ELx = u.PC` (the faulting PC is the return address), its PC is on a synchronous vector slot
(bits [8:7] = 0), `HCR_EL2` and the user registers (`projRegs`) are the cycle start's, and
`SPSR_ELx` is the entry's saved PSR from a `Reads` query at a state whose `PSTATE.BTYPE`,
`PSTATE.nRW` and features are the cycle start's (so `EntryReadsView.psr_btype_of_reads` gives
the saved BTYPE = `u.PSTATE.BTYPE` under FEAT_BTI). -/
theorem el_ne0_fetchAbort_exit_poll [IsaWitness.ModelIface.Step.StepFacts]
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    (hall : ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc true) u.regs._PC).alts, alt.outcome = .fault k lvl)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    ((¬ (∃ req s0 s1, cycleDraws u = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1)) ∧
      (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s')) ∨
    ∃ (el : BitVec 2), (el = 1#2 ∨ el = 2#2) ∧ s'.regs.PSTATE.EL = el ∧
      s'.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
      s'.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs ∧
      projRegs s' = projRegs u ∧
      (Translate.runVal (TranslationRegime EL0) u = some .Regime_EL20 →
        ∀ x, Translate.el0ReadByte? s' x = Translate.el0ReadByte? u x ∧
          Translate.el0FetchPA? s' x = Translate.el0FetchPA? u x) ∧
      ∃ (p : State) (q : EntryQ) (d : EntryDraws) (rec : ExceptionRecord),
        q.Reads el rec 0 p ∧ s'.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        p.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE ∧ p.regs.PSTATE.nRW = u.regs.PSTATE.nRW ∧
        p.regs.FeatureImpl = u.regs.FeatureImpl ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled p).1
          ((Register.HCR_EL2.get u.regs).getLsbD 27) false ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled u).1
          ((Register.HCR_EL2.get u.regs).getLsbD 27) false := by
  rcases CertiFFI.Card.Rules.Release.Export.CardFetchAbort.el_ne0_fetchAbort_poll (H := H) (hCfg := hCfg)
      (wr := wr) (hS := hS) (hal := hal) (hall := hall) (hrun := hrun) (hel := hel)
    with hirq | ⟨s4, tE, drawn, hRF, hF, hout, hend, hproj, -⟩
  · exact .inl hirq
  obtain ⟨tE', hF', -, hpost, entry, el, rec, hrest, ctx, quiet, htake, hlv, htgt⟩ :=
    CertiFFI.Card.Execution.Release.Export.FetchFaultAt.fetchFault_at H hRF hal hall
  rw [hF] at hF'
  have htE : tE' = tE := by injection hF' with _ h; exact h.symm
  subst htE
  have obs := ((IsaWitness.Std.Exception.Iesb.takeException_observed el rec u.regs._PC 0
    entry ctx quiet).2 _ _ htake).2
  have obs0 := obs
  have bits := receiptBits0 obs
  obtain ⟨q, d, hreads, helr, hspsr, hps, _, _, hfp, _, _⟩ := obs
  have elE : tE'.regs.PSTATE.EL = el := by
    rw [hps]
    cases hg : q.gcs <;> cases hn : q.nmi <;> cases hp : q.panSet <;> cases hu : q.uao <;>
      cases hb : q.bti <;> cases hs : q.ssbs <;> cases hm : q.mte <;>
      simp [entryPState, hg, hn, hp, hu, hb, hs, hm]
  have idle := hpost.1
  have branch := hpost.2.2.2.1
  obtain ⟨hpc, hlev, hbank⟩ := IsaWitness.Std.SveV1.takenBank idle branch hend.1
  obtain ⟨v, hR4, mem4, -, cfg4⟩ :=
    CertiFFI.Card.Execution.Cycle.Export.MemFetchProj.reachFetch_frame H.toS3HypG hRF
  have ps4 : s4.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE := by rw [hR4]; rfl
  have rw4 : s4.regs.PSTATE.nRW = u.regs.PSTATE.nRW := by rw [hR4]; rfl
  have ft4 : s4.regs.FeatureImpl = u.regs.FeatureImpl := by rw [hR4]; rfl
  have pe := psr_of_restore hrest (by decide) (by decide) (by decide)
  -- HCR: s' banks = tE's; tE' vs entry (entry footprint); entry vs s4 (fetchEntryFp); s4 vs u
  have h1 : Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get tE'.regs := by
    show s'.regs.bank_BitVec_64 .HCR_EL2 = tE'.regs.bank_BitVec_64 .HCR_EL2
    rw [hbank]
  have h2 := hcr_of_restore hfp (by rcases hlv with rfl | rfl <;> decide)
  have h3 := hcr_of_restore hrest (by decide)
  have h4 : Register.HCR_EL2.get s4.regs = Register.HCR_EL2.get u.regs := by rw [hR4]; rfl
  -- (d) the EL0 views: s' ~ tE (userEnd frame), tE ~ entry (entry receipt), entry ~ s4
  -- (fetchEntryFp restore), s4 ~ u (reachFetch_frame)
  have dE : ∀ l ∈ IsaWitness.Std.ArchFacts.translationControlLocs,
      ∀ y ∈ fetchEntryFp, y.overlaps l = false := by decide +kernel
  have dZ : ∀ l ∈ IsaWitness.Std.ArchFacts.translationControlLocs,
      ∀ y ∈ IsaWitness.ModelIface.Step.UserEndFrame.userEndFp, y.overlaps l = false := by
    decide +kernel
  have cfgE : ∀ va, Translate.cfgAt entry va = Translate.cfgAt s4 va := fun va =>
    IsaWitness.Export.C2.cfgAtControlLocal s4 entry va
      (fun l hl => agree1 hrest l (dE l hl) l (List.mem_singleton_self l))
  have cfgS : ∀ va, Translate.cfgAt s' va = Translate.cfgAt tE' va := fun va =>
    IsaWitness.Export.C2.cfgAtControlLocal tE' s' va (fun l hl =>
      IsaWitness.ModelIface.Step.UserEndFrame.Facts.userEnd_agree tE' s' hpost.1 hpost.2.1 hend.1 l
        (dZ l hl) l (List.mem_singleton_self l))
  have elEn : entry.regs.PSTATE.EL = EL0 := by
    have e := agree1 hrest (.pstate .EL) (by decide) _ (List.mem_singleton_self _)
    have e' := (congrArg (fun r : Regs => r.PSTATE.EL) e.symm).trans rfl
    rw [show entry.regs.PSTATE.EL = s4.regs.PSTATE.EL from e', hR4]; exact H.ready.el0
  have views : Translate.runVal (TranslationRegime EL0) u = some .Regime_EL20 →
      ∀ x, Translate.el0ReadByte? s' x = Translate.el0ReadByte? u x ∧
        Translate.el0FetchPA? s' x = Translate.el0FetchPA? u x := by
    intro host
    have hIn : Translate.InScope u u.regs._PC acc c := by cases H.tr <;> assumption
    have cfgEu : ∀ va, Translate.cfgAt entry va = Translate.cfgAt u va := fun va =>
      (cfgE va).trans (cfg4 va)
    have hc : Translate.cfgAt entry u.regs._PC = some c := (cfgEu _).trans hIn.cfg
    have hostE : Translate.runVal (TranslationRegime EL0) entry = some .Regime_EL20 :=
      (IsaWitness.Release.Export.SvcCycle.regime_of_cfgEq hIn.cfg (cfgEu _)).trans host
    obtain ⟨-, cfgT, -⟩ := IsaWitness.Release.Export.SvcCycle.keeps_of_receipt hlv obs0 elEn
      (pe.2.1.trans (rw4.trans H.ready.aarch64)) hc hostE
    have hcfg : ∀ x, Translate.cfgAt s' x = Translate.cfgAt u x := fun x =>
      (cfgS x).trans ((cfgT x).trans (cfgEu x))
    have hmem : s'.mem = u.mem := by
      obtain ⟨_, _, _, _, _, _, _, hR', _⟩ := hout
      obtain ⟨_, _, _, _, _, _, _, _, _, m, _⟩ := hR'
      exact hend.2.1.memPreserved.trans (m.trans mem4)
    have hmemOf : Translate.memOf s' = Translate.memOf u := by unfold Translate.memOf; rw [hmem]
    intro x
    exact ⟨by simp only [Translate.el0ReadByte?, hcfg x, hmemOf, hmem],
      by simp only [Translate.el0FetchPA?, hcfg x, hmemOf]⟩
  refine .inr ⟨el, hlv, hlev.trans elE, by rw [hbank]; exact helr, by rw [hpc]; exact bits,
    by rw [h1, h2, h3, h4], hproj, views, entry, q, d, rec, hreads, by rw [hbank]; exact hspsr,
    pe.1.trans ps4, pe.2.1.trans rw4, pe.2.2.trans ft4, by rw [htgt, h3, h4], by
      have sc := scr_of_restore hrest (by decide) (by decide)
      rw [htgt, h3, h4, el2En_congr H.ready.noAArch32Above H.ready.aa64el0 (pe.2.2.trans ft4)
        (sc.1.trans (by rw [hR4]; rfl))]⟩

/-- Projection forgetting the interrupt poll. -/
theorem el_ne0_fetchAbort_exit [IsaWitness.ModelIface.Step.StepFacts]
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c acc)
    (hCfg : CfgScope u) (wr : WitnessedRetry inv u c acc)
    (hS : S3RunScope real @LandScopeQ357S inv u)
    (hal : u.regs._PC.toNat % 4 = 0)
    (hall : ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc true) u.regs._PC).alts, alt.outcome = .fault k lvl)
    {s' : State} (hrun : (__TopLevel (real := real) () : SailM Unit) u = .ok () s')
    (hel : s'.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls u s') ∨
    ∃ (el : BitVec 2), (el = 1#2 ∨ el = 2#2) ∧ s'.regs.PSTATE.EL = el ∧
      s'.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
      s'.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get s'.regs = Register.HCR_EL2.get u.regs ∧
      projRegs s' = projRegs u ∧
      (Translate.runVal (TranslationRegime EL0) u = some .Regime_EL20 →
        ∀ x, Translate.el0ReadByte? s' x = Translate.el0ReadByte? u x ∧
          Translate.el0FetchPA? s' x = Translate.el0FetchPA? u x) ∧
      ∃ (p : State) (q : EntryQ) (d : EntryDraws) (rec : ExceptionRecord),
        q.Reads el rec 0 p ∧ s'.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        p.regs.PSTATE.BTYPE = u.regs.PSTATE.BTYPE ∧ p.regs.PSTATE.nRW = u.regs.PSTATE.nRW ∧
        p.regs.FeatureImpl = u.regs.FeatureImpl ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled p).1
          ((Register.HCR_EL2.get u.regs).getLsbD 27) false ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled u).1
          ((Register.HCR_EL2.get u.regs).getLsbD 27) false := by
  exact Or.imp And.right id (el_ne0_fetchAbort_exit_poll I hI H hCfg wr hS hal hall hrun hel)

end card

end CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit
