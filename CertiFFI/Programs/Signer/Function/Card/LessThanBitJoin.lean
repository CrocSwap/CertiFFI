module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoinBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoinData
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet
public import OSWitness.Standard.V1RseqIso
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit
public import OSWitness.Standard.V1Join
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Progress
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Rebuild
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Exit
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTrust
public import OSWitness.Standard.V1CallLinuxA
public import OSWitness.Standard.V1SeqViewProof
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.InterruptView
public import CertiFFI.Card.Rules.Release.Export.CardExitHcr
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBitJoin (Phase C M1b' J5'/J6; D1746). A `defs` row: NOT citable.

The lessThanBit card over a v1 sequential view (`OSWitness.Standard.V1Join.line_join`):
`card_joinX` (generic in the kept image `X`, over the card's step safety) and `card_v1X` (the v1
Linux deployment, `X := XView`, step safety from `card_stepSafeV`). Discharged here: `hUser`
(`userCycle_of_sail`), `hHostCyc` (`hostCfg_cycle`), `hEntryQ` (`entryQ_of_route`), `hexit`
(`exit_of_body`), `hlow`/`hkind` (`irq_of_bodyV`), `hNoSvc`/`hNoEmu`, `hw` (`words_noEret`).
The remaining inputs and their classes are listed at `card_v1X`.

Scope (reviewer-2, boss (b3)): guaranteed up to the thread's first kernel entry; past it, only
while the view presents each entry as a resume event. The stop is exactly `Final ∨ EL ≠ 0`.
-/
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open OSWitness.Standard.V1Join (BlockStep NoBlockAt NoStopAt ownStep_inv resume_quiet)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.V1Join

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Interrupt.Entry (HostCfg)
set_option linter.unusedSectionVars false
set_option autoImplicit false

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
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)

theorem nonRaiser_words : ∀ k, k < 35 → NonRaiserWord (words k) = true := by decide +kernel

/-- **`hUser`, discharged.** A model cycle from a card cycle start that ends at EL0 is a card
`UserCycle`. -/
theorem userCycle_of_sail (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (hk : k < 35)
    (p s' : State) (hR : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p))
    (hc : OSWitness.Machine.SailCycleV42 real p s') (hel : s'.regs.PSTATE.EL = 0#2) :
    UserCycle real inv p s' := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, -, -, -, -, -, hw, hal, -⟩ := hR
  have hIn : IsaWitness.Std.Translate.InScope (seeReset p) (seeReset p).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  exact IsaWitness.Release.Export.CardJoinKit.userCycle_of_run I hI H hcs hWR hRS (words k) hw sc
    (nonRaiser_words k hk) hc hel

/-! ## X: the card's code and data bytes in the EL0 view (boss 10:30Z split, my part)

`CodeImage` (Defs) and `DataImage` are user-view facts (`el0ReadByte?` is `userMem`,
`el0FetchPA?` is `userMap`'s exec permission), carried next to the card's `Inv`
(`card_stepSafeV`, `X := XView`). Across a
kernel event the content comes from `ViewKept` on `F` (content = `userMem` where resident). The
residency itself at `s'` is the R1 premise (`ResidentX`), stated in exactly this view form. -/

section XImage
open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?)

/-- Content kept by the view, read back where resident. -/
theorem mem_of_viewKept {O : OSContract} {F : VA → Prop} {k k' : O.K} {u u' : UserSide}
    (hv : ViewKept O F k u k' u') {va : VA} {b : BitVec 8} (hF : F va) (hb : u.mem va = some b)
    (hres : (u'.mem va).isSome) : u'.mem va = some b := by
  have h := hv.2.2 va hF
  unfold AddrSpaceSpec.content at h
  rw [hb] at h
  cases h' : u'.mem va with
  | none => rw [h'] at hres; cases hres
  | some b' => rw [h'] at h; simpa using h

/-- **X across a kernel event.** The view on `F ⊇ Fc` kept from `t` to `s'`, `X` at `t` and `Fc`
resident at `s'` give `X` at `s'`. -/
theorem x_of_viewKept {O : OSContract} {F : VA → Prop} {k k' : O.K} {t s' : State}
    (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (hFc : ∀ va, InFc base pa pb va → F va)
    (hv : ViewKept O F k (userSide t) k' (userSide s'))
    (hC : CodeImage base t) (hD : DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 t)
    (hR : ResidentX base pa pb s') :
    CodeImage base s' ∧ DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 s' := by
  have hkeep : ∀ va b, InFc base pa pb va → el0ReadByte? t va = some b →
      el0ReadByte? s' va = some b := fun va b hin hb =>
    mem_of_viewKept (u := userSide t) (u' := userSide s') hv (hFc va hin) hb (hR.1 va hin)
  have hcode : ∀ j, j < 35 → ∀ i, i < 4 →
      InFc base pa pb (base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i) := by
    intro j hj i hi
    refine .inl ⟨4 * j + i, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfetch : ∀ j, j < 35 → ∀ i, i < 4 →
      (el0FetchPA? s' (base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i)).isSome := by
    intro j hj i hi
    have h := hR.2 (4 * j + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨r0, r1, r2, r3, -, -, -, -⟩ := hC j hj
    have c0 := hcode j hj 0 (by omega)
    have f0 := hfetch j hj 0 (by omega)
    simp only [BitVec.add_zero] at c0 f0
    exact ⟨hkeep _ _ c0 r0, hkeep _ _ (hcode j hj 1 (by omega)) r1,
      hkeep _ _ (hcode j hj 2 (by omega)) r2, hkeep _ _ (hcode j hj 3 (by omega)) r3, f0,
      hfetch j hj 1 (by omega), hfetch j hj 2 (by omega), hfetch j hj 3 (by omega)⟩
  · obtain ⟨ha, hb⟩ := hD i hi
    exact ⟨hkeep _ _ (.inr ⟨i, hi, .inl rfl⟩) ha, hkeep _ _ (.inr ⟨i, hi, .inr rfl⟩) hb⟩

end XImage

/-! ## X entry frame, E3: LinuxQuiet across a kernel entry that keeps the EL0 read view

`LinuxQuiet` depends on the user side only through the content (`rseq_cs` reads `0`), and the
content reads the user side only through `userMem = el0ReadByte?`. So an entry that keeps
`el0ReadByte?` (an interrupt entry: `view_of_interrupt`, IsaWitness E2) keeps `LinuxQuiet`. -/
section EntryQuiet
open OSWitness.Linux (linuxOS)
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg

theorem linuxQuiet_of_mem {tid : Nat} {F : VA → Prop} {k : OSWitness.Linux.LinuxK} {p t : State}
    (hm : ∀ x, IsaWitness.Std.Translate.el0ReadByte? t x =
      IsaWitness.Std.Translate.el0ReadByte? p x)
    (hq : LinuxQuiet tid F k (userSide p)) : LinuxQuiet tid F k (userSide t) := by
  have hc : OSWitness.Linux.space.content k (userSide t) =
      OSWitness.Linux.space.content k (userSide p) := by
    funext va
    simp only [AddrSpaceSpec.content, userSide, userMem, hm]
  exact
    { handled := hq.handled
      single := hq.single
      rseq := fun a ha => by rw [hc]; exact hq.rseq a ha
      lazy := hq.lazy
      low := hq.low }

/-- **Quiet from a low-half read frame** (Doug: quiet reads at user VAs, below `2^48`). `LinuxQuiet`
reads the user side only at the rseq `rseq_cs` field, which `LinuxQuiet.low` puts in the low half;
so a frame on the low half (`bit 55 = 0`) keeps it. -/
theorem linuxQuiet_of_memLow {tid : Nat} {F : VA → Prop} {k : OSWitness.Linux.LinuxK} {p t : State}
    (hm : ∀ x : BitVec 64, x.getLsbD 55 = false →
      IsaWitness.Std.Translate.el0ReadByte? t x = IsaWitness.Std.Translate.el0ReadByte? p x)
    (hq : LinuxQuiet tid F k (userSide p)) : LinuxQuiet tid F k (userSide t) :=
  { handled := hq.handled, single := hq.single, lazy := hq.lazy, low := hq.low
    rseq := fun a ha => by
      obtain ⟨h0, hf⟩ := hq.rseq a ha
      refine ⟨?_, hf⟩
      rw [OSWitness.Standard.readLE_congr (m := OSWitness.Linux.space.content k (userSide p))
        (fun i hi => by
          simp only [AddrSpaceSpec.content, userSide, userMem]
          rw [hm _ (hq.low a ha i hi)])]
      exact h0 }

/-- **`hQuietCyc` from sve-byte's `body_read_frame`** (low half, `hav` per word). -/
theorem quietCyc_of_frameLow (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64) (g0 : Rs) {tid : Nat} {F : VA → Prop}
    (hfr : ∀ (k : Nat) (s t : State), k < 35 →
        Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → X s → UserCycle real inv s t →
      ∀ x : BitVec 64, x.getLsbD 55 = false →
        IsaWitness.Std.Translate.el0ReadByte? t x = IsaWitness.Std.Translate.el0ReadByte? s x) :
    ∀ k p s', LinuxQuiet tid F k (userSide p) →
      BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → UserCycle real inv p s' →
      LinuxQuiet tid F k (userSide s') := by
  rintro k p s' hq ⟨⟨j, hj, -, hInv, hX⟩, -⟩ hc
  exact linuxQuiet_of_memLow (hfr j p s' hj hInv hX hc) hq

/-- **E3, `hEntryQ`.** A kernel entry from a `BodyV` state keeps `LinuxQuiet`. The entry is an
interrupt (`hexit`: surge's E1' adapter `Exit.card_exit_hcr`, given `RouteQuiet`, which `HostCfg`'s
`TGE = 1` gives); an interrupt entry keeps the EL0 read view (`view_of_interrupt_see`, IsaWitness
E2), with E2's `host` from `HostCfg`, FEAT_RME off from the Ready fetch configuration
(`rmeOff_of_cfgAt`) and `HCR_EL2` from E1'.
MODEL-TRUE, PROOF PENDING (needs no trust): `hlow` ← the interrupt-selection lemma (surge): under
`SCR_EL3.IRQ = 0` no entry targets EL3, since the model's FIQ and SError pending are constant false.
Must be proved before anything is called a release claim. -/
theorem entryQ_of_route {tid : Nat} {F : VA → Prop}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hexit : ∀ p t, Body I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset p).regs →
      OSWitness.Machine.SailCycleV42 real p t → t.regs.PSTATE.EL ≠ 0#2 →
      ∃ cls, InterruptOutcome cls (seeReset p) t ∧
        ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get (seeReset p).regs)
    (hlow : ∀ p t, BodyV I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      t.regs.PSTATE.EL ≠ 3#2) :
    ∀ k p t, LinuxQuiet tid F k (userSide p) →
      BodyV I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      EntryStep real p t → LinuxQuiet tid F k (userSide t) := by
  intro k p t hq hBV hE
  obtain ⟨hc, hel0, hel⟩ := hE
  have hlo := hlow p t hBV ⟨hc, hel0, hel⟩
  obtain ⟨hB, hh, htge, -⟩ := hBV
  obtain ⟨cls, hint, hhcr⟩ := hexit p t hB (Or.inl htge) hc hel
  obtain ⟨_, -, -, -, _, _, H, -⟩ := hB
  have ho : featureAt (seeReset p).regs .FEAT_RME = false := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;>
      exact IsaWitness.Std.Leak.AtEL.Irq.rmeOff_of_cfgAt hs.cfg
  have hv := IsaWitness.Std.Leak.AtEL.Irq.view_of_interrupt_see hint H.ready.el0 H.ready.aarch64
    ho hh hlo hhcr
  exact linuxQuiet_of_mem (fun x => (hv x).1) hq

/-- The entry keeps the EL0 data view (`view_of_interrupt_see`), the memory half of
`entryQ_of_route`. -/
theorem entryMem_of_route (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hexit : ∀ p t, Body I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset p).regs →
      OSWitness.Machine.SailCycleV42 real p t → t.regs.PSTATE.EL ≠ 0#2 →
      ∃ cls, InterruptOutcome cls (seeReset p) t ∧
        ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get (seeReset p).regs)
    (hlow : ∀ p t, BodyV I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      t.regs.PSTATE.EL ≠ 3#2) :
    ∀ p t, BodyV I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      ∀ x, IsaWitness.Std.Translate.el0ReadByte? t x =
        IsaWitness.Std.Translate.el0ReadByte? p x := by
  intro p t hBV hE
  obtain ⟨hc, hel0, hel⟩ := hE
  have hlo := hlow p t hBV ⟨hc, hel0, hel⟩
  obtain ⟨hB, hh, htge, -⟩ := hBV
  obtain ⟨cls, hint, hhcr⟩ := hexit p t hB (Or.inl htge) hc hel
  obtain ⟨_, -, -, -, _, _, H, -⟩ := hB
  have ho : featureAt (seeReset p).regs .FEAT_RME = false := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;>
      exact IsaWitness.Std.Leak.AtEL.Irq.rmeOff_of_cfgAt hs.cfg
  have hv := IsaWitness.Std.Leak.AtEL.Irq.view_of_interrupt_see hint H.ready.el0 H.ready.aarch64
    ho hh hlo hhcr
  exact fun x => (hv x).1

open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?) in
/-- **X at the entry state.** The image facts read only `el0ReadByte?` and `el0FetchPA?`, so a
step that keeps both views (an interrupt entry: `view_of_interrupt_see`) keeps X. -/
theorem x_of_views {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {p t : State}
    (hv : ∀ x, el0ReadByte? t x = el0ReadByte? p x ∧ el0FetchPA? t x = el0FetchPA? p x)
    (hc : CodeImage base p) (hd : DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 p) :
    CodeImage base t ∧ DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 t := by
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩ := hc j hj
    exact ⟨(hv _).1 ▸ r0, (hv _).1 ▸ r1, (hv _).1 ▸ r2, (hv _).1 ▸ r3,
      (hv _).2 ▸ f0, (hv _).2 ▸ f1, (hv _).2 ▸ f2, (hv _).2 ▸ f3⟩
  · obtain ⟨ha, hb⟩ := hd i hi
    exact ⟨(hv _).1 ▸ ha, (hv _).1 ▸ hb⟩

/-- At `linuxOS`, a non-synchronous entry (IRQ/FIQ/SError) is only ever classified silent, so it
is never `emulated` (`classifyWith`'s non-sync branch). With E1' (every body exit is an interrupt,
`entryKindOf t.PC ≠ .sync` once surge's vector lemma lands) this discharges `hNoEmu`; `hNoSvc` is
vacuous on the same premise. -/
theorem noEmu_of_kind {vvar vdso : VA} {fa} {ent : Entry} {k : OSWitness.Linux.LinuxK}
    {tid : Nat} (h : ent.kind ≠ .sync) :
    ¬ (linuxOS vvar vdso fa).faults.classify ent k tid .emulated :=
  OSWitness.Standard.linuxOS_async_not_emulated h

/-- `steps_inv` started at an own-step boundary `i0` (the card's entry) instead of the launch: `J`
at `i0`, kept by every own-step kind until a `Stop` state, holds or has stopped at every boundary
`i0 + n` reached with no block and no stop in `[i0, i0 + n)`. -/
private theorem steps_from {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    (J Stop : O.K → State → Prop)
    (hEnv : ∀ {k s k' p}, J k s → EnvChain O D tid k s k' p → J k' p)
    (hCyc : ∀ {k p s'}, J k p → SailCycleV42 real p s' → J k s' ∨ Stop k s')
    (hRes : ∀ {k p t s' k'}, J k p → EntryStep real p t → O.Event p t k tid (.resume s' tid k') →
      J k' s' ∨ Stop k' s')
    (hWake : ∀ {k p s' k'}, J k p → p.regs.PSTATE.EL ≠ 0#2 → (∃ r, O.threads.saved k tid = some r ∧
      ((∃ r', WakeRegs r r' ∧ O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ k tid
        (.resume s' tid k')) ∨ (s' = p ∧ k' = k))) → J k' s' ∨ Stop k' s')
    {x : RealRun} {main : Nat} {ys : List State} {ks : List O.K}
    (hlen : ks.length = ys.length + 1)
    (hstep : ∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' →
      ks[i]? = some k → ks[i + 1]? = some k' → OwnStep O real D tid k s k' s')
    {i0 : Nat} {s0 : State} {k0 : O.K} (hs0 : prevState x main ys i0 = some s0)
    (hk0 : ks[i0]? = some k0) (hJ0 : J k0 s0) :
    ∀ n, i0 + n ≤ ys.length →
      (∀ j, i0 ≤ j → j < i0 + n → NoBlockAt O real D tid x main ys ks j) →
      (∀ j, i0 ≤ j → j < i0 + n → NoStopAt Stop x main ys ks j) →
      ∀ s k, prevState x main ys (i0 + n) = some s → ks[i0 + n]? = some k → J k s ∨ Stop k s := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ s k hs hk
    rw [Nat.add_zero, hs0] at hs
    rw [Nat.add_zero, hk0] at hk
    cases hs; cases hk
    exact .inl hJ0
  | succ n ih =>
    intro hi hnb hns s' k' hs' hk'
    have hy : ys[i0 + n]? = some s' := hs'
    have hk'' : ks[i0 + n + 1]? = some k' := hk'
    obtain ⟨s, hs⟩ : ∃ s, prevState x main ys (i0 + n) = some s := by
      cases n with
      | zero => exact ⟨s0, hs0⟩
      | succ m =>
        refine ⟨ys[i0 + m]'(by omega), ?_⟩
        show ys[i0 + m]? = _
        simp
    obtain ⟨k, hk⟩ : ∃ k, ks[i0 + n]? = some k := ⟨ks[i0 + n]'(by omega), by simp⟩
    have hJS := ih (by omega) (fun j h1 _ => hnb j h1 (by omega))
      (fun j h1 _ => hns j h1 (by omega)) s k hs hk
    have hJ : J k s := hJS.resolve_right (hns (i0 + n) (by omega) (by omega) s k hs hk)
    rcases ownStep_inv J Stop hEnv hCyc hRes hWake hJ (hstep (i0 + n) s s' k k' hs hy hk hk'')
      with h | h
    · exact h
    · exact absurd h (hnb (i0 + n) (by omega) (by omega) s s' k k' hs hy hk hk'')

/-- `ownStep_inv` for a step witnessed by `OwnStepW P`: `hEnv` gets the env chain's `P`, `hRes`
the target's `R`. -/
private theorem ownStepW_inv {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    (J Stop : O.K → State → Prop) (P : O.K → State → O.K → State → Prop) (R : State → Prop)
    (hEnv : ∀ {k s k' p}, J k s → EnvChain O D tid k s k' p → P k s k' p → J k' p)
    (hCyc : ∀ {k p s'}, J k p → SailCycleV42 real p s' → R s' → J k s' ∨ Stop k s')
    (hRes : ∀ {k p t s' k'}, J k p → EntryStep real p t → O.Event p t k tid (.resume s' tid k') →
      R s' → J k' s' ∨ Stop k' s')
    (hWake : ∀ {k p s' k'}, J k p → p.regs.PSTATE.EL ≠ 0#2 → (∃ r, O.threads.saved k tid = some r ∧
      ((∃ r', WakeRegs r r' ∧ O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ k tid
        (.resume s' tid k')) ∨ (s' = p ∧ k' = k))) → J k' s' ∨ Stop k' s')
    {k k' : O.K} {s s' : State} (hJ : J k s) (h : OwnStepW O P real D tid k s k' s') (hR : R s') :
    (J k' s' ∨ Stop k' s') ∨ BlockStep O real D tid k s k' s' := by
  obtain ⟨kp, p, henv, hP, hcyc | ⟨t, he, hev⟩ | ⟨t, he, hev, hst⟩ | ⟨hel, hw⟩⟩ := h
  · exact .inl (hcyc.2.2.2 ▸ hCyc (hEnv hJ henv hP) hcyc.1 hR)
  · exact .inl (hRes (hEnv hJ henv hP) he hev hR)
  · exact .inr ⟨kp, p, t, henv, he, hev, hst⟩
  · exact .inl (hWake (hEnv hJ henv hP) hel hw)

/-- `steps_from` over a window `[i0, iE)` whose own steps are witnessed by `OwnStepW P` and whose
targets satisfy `R` (`TrustV`'s window clauses). -/
private theorem steps_fromW {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    (J Stop : O.K → State → Prop) (P : O.K → State → O.K → State → Prop) (R : State → Prop)
    (hEnv : ∀ {k s k' p}, J k s → EnvChain O D tid k s k' p → P k s k' p → J k' p)
    (hCyc : ∀ {k p s'}, J k p → SailCycleV42 real p s' → R s' → J k s' ∨ Stop k s')
    (hRes : ∀ {k p t s' k'}, J k p → EntryStep real p t → O.Event p t k tid (.resume s' tid k') →
      R s' → J k' s' ∨ Stop k' s')
    (hWake : ∀ {k p s' k'}, J k p → p.regs.PSTATE.EL ≠ 0#2 → (∃ r, O.threads.saved k tid = some r ∧
      ((∃ r', WakeRegs r r' ∧ O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ k tid
        (.resume s' tid k')) ∨ (s' = p ∧ k' = k))) → J k' s' ∨ Stop k' s')
    {x : RealRun} {main : Nat} {ys : List State} {ks : List O.K}
    (hlen : ks.length = ys.length + 1) {i0 iE : Nat}
    (hstep : ∀ i s s' k k', i0 ≤ i → i < iE → prevState x main ys i = some s → ys[i]? = some s' →
      ks[i]? = some k → ks[i + 1]? = some k' → OwnStepW O P real D tid k s k' s' ∧ R s')
    {s0 : State} {k0 : O.K} (hs0 : prevState x main ys i0 = some s0)
    (hk0 : ks[i0]? = some k0) (hJ0 : J k0 s0) :
    ∀ n, i0 + n ≤ iE → i0 + n ≤ ys.length →
      (∀ j, i0 ≤ j → j < i0 + n → NoBlockAt O real D tid x main ys ks j) →
      (∀ j, i0 ≤ j → j < i0 + n → NoStopAt Stop x main ys ks j) →
      ∀ s k, prevState x main ys (i0 + n) = some s → ks[i0 + n]? = some k → J k s ∨ Stop k s := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ s k hs hk
    rw [Nat.add_zero, hs0] at hs
    rw [Nat.add_zero, hk0] at hk
    cases hs; cases hk
    exact .inl hJ0
  | succ n ih =>
    intro hiE hi hnb hns s' k' hs' hk'
    have hy : ys[i0 + n]? = some s' := hs'
    have hk'' : ks[i0 + n + 1]? = some k' := hk'
    obtain ⟨s, hs⟩ : ∃ s, prevState x main ys (i0 + n) = some s := by
      cases n with
      | zero => exact ⟨s0, hs0⟩
      | succ m =>
        refine ⟨ys[i0 + m]'(by omega), ?_⟩
        show ys[i0 + m]? = _
        simp
    obtain ⟨k, hk⟩ : ∃ k, ks[i0 + n]? = some k := ⟨ks[i0 + n]'(by omega), by simp⟩
    have hJS := ih (by omega) (by omega) (fun j h1 _ => hnb j h1 (by omega))
      (fun j h1 _ => hns j h1 (by omega)) s k hs hk
    have hJ : J k s := hJS.resolve_right (hns (i0 + n) (by omega) (by omega) s k hs hk)
    obtain ⟨hW, hR⟩ := hstep (i0 + n) s s' k k' (by omega) (by omega) hs hy hk hk''
    rcases ownStepW_inv J Stop P R hEnv hCyc hRes hWake hJ hW hR with h | h
    · exact h
    · exact absurd h (hnb (i0 + n) (by omega) (by omega) s s' k k' hs hy hk hk'')

/-- Body states are at EL0 (`Ready`'s `el0`, read through `seeReset`). -/
private theorem el0_of_bodyXV (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64) (g0 : Rs) (p : State)
    (h : BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p) :
    p.regs.PSTATE.EL = 0#2 := by
  obtain ⟨⟨k, hk, -, hInv, -⟩, -⟩ := h
  obtain ⟨c0, acc0, H, -⟩ := hInv.2
  exact H.ready.el0

/-- **J5'X.** The join over `card_stepSafeR` (sve-byte): `J = Quiet ∧ BodyXV`, so the LDP objects'
readability (in `X`) is carried at every index and the card's `hRebuild` is discharged; what is
the card's step safety `hs` (`card_stepSafeR`/`card_stepSafeV`) over `Inv ∧ X` (view facts across a
cycle), and the RET bound `hx`. -/
theorem card_joinX {O : OSContract} {D : DeploymentConstraints O} {tidOf : Nat → O.Tid}
    {main : Nat} {x : RealRun} {F : VA → Prop} {Quiet : O.K → UserSide → Prop}
    (L : QuietLaws O (tidOf main) F Quiet) (X : State → Prop)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hs : StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30)
    (hHostCyc : ∀ p s', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
        UserCycle real inv p s' →
      BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' → HostCfg (seeReset s'))
    (hQuietCyc : ∀ k p s', Quiet k (userSide p) →
        BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → UserCycle real inv p s' →
      Quiet k (userSide s'))
    (hEntryQ : ∀ k p t, Quiet k (userSide p) →
        BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      Quiet k (userSide t))
    (hNoSvc : ∀ p t, BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6)
    (hNoEmu : ∀ k p t, BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      ¬ O.faults.classify (entryOf p t) k (tidOf main) .emulated)
    (hRes : ∀ k p t s' k', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
        EntryStep real p t →
      O.Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept O F k (userSide t) k' (userSide s') →
          BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s')
    (hEnv : ∀ {k s k' p}, Quiet k (userSide s) ∧
        BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s → EnvChain O D (tidOf main) k s k' p →
      Quiet k' (userSide p) ∧ BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p)
    (hv : SeqViewV1 O real D tidOf main x) :
    ∃ (k0 : O.K) (ys : List State) (ks : List O.K),
      LaunchK O tidOf main x k0 ∧ ys.map userSide = (x.states main).map userSide ∧
      ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
      ∀ i0 s0 kE, prevState x main ys i0 = some s0 → ks[i0]? = some kE →
        Quiet kE (userSide s0) → BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s0 →
      ∀ i, i0 ≤ i → i ≤ ys.length →
        (∀ j, i0 ≤ j → j < i → NoBlockAt O real D (tidOf main) x main ys ks j) →
        (∀ j, i0 ≤ j → j < i → NoStopAt (fun _ s => (s.regs._PC = g0.x30 ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨ s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
        ∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (Quiet k (userSide s) ∧ BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s) ∨
            ((s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨
              s.regs.PSTATE.EL ≠ 0#2) := by
  have hStep : ∀ p s', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real inv p s' → BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' ∨
        (s'.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s') := by
    rintro p s' hBV hc
    obtain ⟨⟨k, hk, hpc, hInv, hXp⟩, -⟩ := id hBV
    have hin : InLine base 35 p.regs._PC := ⟨k, hk, hpc⟩
    rcases (hs _ p s' hin rfl (.inl ⟨k, hk, hpc, hInv, hXp⟩) hc).1 with
      ⟨k', hk', hpc', hInv', hX'⟩ | hf
    · have hb : BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' := ⟨k', hk', hpc', hInv', hX'⟩
      exact .inl ⟨hb, hHostCyc p s' hBV hc hb⟩
    · exact .inr hf
  obtain ⟨k0, ys, ks, hL, hys, hlen, hk0, hstep, -⟩ := hv
  refine ⟨k0, ys, ks, hL, hys, hlen, hk0, ?_⟩
  intro i0 s0 kE hs0 hkE hq0 hB0 i hi0 hi hnb hns s k hsi hki
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi0
  refine steps_from
    (fun k s => Quiet k (userSide s) ∧ BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s)
    (fun _ s => (s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨
      s.regs.PSTATE.EL ≠ 0#2) hEnv ?_ ?_
    (fun ⟨_, hB⟩ hel _ =>
      absurd (el0_of_bodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 _ hB) hel)
    hlen hstep hs0 hkE ⟨hq0, hB0⟩ n hi hnb hns s k hsi hki
  · intro k p s' ⟨hq, hB⟩ hc
    by_cases hel : s'.regs.PSTATE.EL = 0#2
    · obtain ⟨⟨j, hj, -, hInv, -⟩, -⟩ := id hB
      have hu := userCycle_of_sail I hI inv a0 a1 a2 a3 b0 b1 b2 b3 j hj p s' hInv.2 hc hel
      rcases hStep p s' hB hu with hB' | hf
      · exact .inl ⟨hQuietCyc k p s' hq hB hu, hB'⟩
      · exact .inr (.inl hf)
    · exact .inr (.inr hel)
  · intro k p t s' k' ⟨hq, hB⟩ he hev
    obtain ⟨hv', hq'⟩ := resume_quiet L (hEntryQ k p t hq hB he) (hNoSvc p t hB he)
      (hNoEmu k p t hB he) hev
    exact .inl ⟨hq', hRes k p t s' k' hB he hev hv'⟩

/-- **J5'W.** `card_joinX` for ONE card entry over a given view, with the window form: the own
steps in `[i0, iE)` are witnessed by `OwnStepW P` and their targets satisfy `R`, which `hEnv` and
`hRes` may use (`TrustV` supplies both, `card_v1T`). The line also keeps a further invariant `G`
(the frame at return, F4) given its three step laws (card cycle, resume, env chain). -/
theorem card_lineX {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {F : VA → Prop} {Quiet : O.K → UserSide → Prop}
    (L : QuietLaws O tid F Quiet) (X : State → Prop)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hs : StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30)
    (hHostCyc : ∀ p s', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real inv p s' →
      BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' → HostCfg (seeReset s'))
    (hQuietCyc : ∀ k p s', Quiet k (userSide p) →
      BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real inv p s' → Quiet k (userSide s'))
    (hEntryQ : ∀ k p t, Quiet k (userSide p) →
      BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      Quiet k (userSide t))
    (hNoSvc : ∀ p t, BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6)
    (hNoEmu : ∀ k p t, BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      ¬ O.faults.classify (entryOf p t) k tid .emulated)
    (P : O.K → State → O.K → State → Prop) (R : State → Prop)
    (hRes : ∀ k p t s' k', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      EntryStep real p t →
      O.Event p t k tid (.resume s' tid k') → ViewKept O F k (userSide t) k' (userSide s') →
      R s' → BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s')
    (G : O.K → State → Prop)
    (hEnv : ∀ {k s k' p}, Quiet k (userSide s) ∧
      BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s ∧ G k s →
      EnvChain O D tid k s k' p → P k s k' p → Quiet k' (userSide p) ∧
        BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p)
    (hGcyc : ∀ k p s', G k p → BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real inv p s' → R s' → G k s')
    (hGres : ∀ k p t s' k', G k p → BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      EntryStep real p t →
      O.Event p t k tid (.resume s' tid k') → ViewKept O F k (userSide t) k' (userSide s') →
      R s' → G k' s')
    (hGenv : ∀ {k s k' p}, Quiet k (userSide s) ∧
      BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s ∧ G k s →
      EnvChain O D tid k s k' p →
      P k s k' p → G k' p)
    {x : RealRun} {main : Nat} {ys : List State} {ks : List O.K}
    (hlen : ks.length = ys.length + 1) {i0 iE : Nat}
    (hstep : ∀ i s s' k k', i0 ≤ i → i < iE → prevState x main ys i = some s → ys[i]? = some s' →
      ks[i]? = some k → ks[i + 1]? = some k' → OwnStepW O P real D tid k s k' s' ∧ R s')
    {s0 : State} {kE : O.K} (hs0 : prevState x main ys i0 = some s0) (hkE : ks[i0]? = some kE)
    (hq0 : Quiet kE (userSide s0)) (hB0 : BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s0)
    (hG0 : G kE s0) (hi0 : i0 ≤ iE) (hi : iE ≤ ys.length)
    (hnb : ∀ j, i0 ≤ j → j < iE → NoBlockAt O real D tid x main ys ks j)
    (hns : ∀ j, i0 ≤ j → j < iE → NoStopAt (fun k s => (s.regs._PC = g0.x30 ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s ∧ G k s) ∨ s.regs.PSTATE.EL ≠ 0#2) x main ys ks j)
    (s : State) (k : O.K) (hsi : prevState x main ys iE = some s) (hki : ks[iE]? = some k) :
    (Quiet k (userSide s) ∧ BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s ∧ G k s) ∨
      ((s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s ∧ G k s) ∨
        s.regs.PSTATE.EL ≠ 0#2) := by
  have hStep : ∀ p s', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real inv p s' → BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' ∨
        (s'.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s') := by
    rintro p s' hBV hc
    obtain ⟨⟨k, hk, hpc, hInv, hXp⟩, -⟩ := id hBV
    have hin : InLine base 35 p.regs._PC := ⟨k, hk, hpc⟩
    rcases (hs _ p s' hin rfl (.inl ⟨k, hk, hpc, hInv, hXp⟩) hc).1 with
      ⟨k', hk', hpc', hInv', hX'⟩ | hf
    · have hb : BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' := ⟨k', hk', hpc', hInv', hX'⟩
      exact .inl ⟨hb, hHostCyc p s' hBV hc hb⟩
    · exact .inr hf
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi0
  refine steps_fromW
    (fun k s => Quiet k (userSide s) ∧ BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s ∧
      G k s)
    (fun k s => (s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s ∧ G k s) ∨
      s.regs.PSTATE.EL ≠ 0#2) P R
    (fun hJ hc hP => ⟨(hEnv hJ hc hP).1, (hEnv hJ hc hP).2, hGenv hJ hc hP⟩) ?_ ?_
    (fun ⟨_, hB, _⟩ hel _ =>
      absurd (el0_of_bodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 _ hB) hel)
    hlen hstep hs0 hkE ⟨hq0, hB0, hG0⟩ n (Nat.le_refl _) hi hnb hns s k hsi hki
  · intro k p s' ⟨hq, hB, hg⟩ hc hR
    by_cases hel : s'.regs.PSTATE.EL = 0#2
    · obtain ⟨⟨j, hj, -, hInv, -⟩, -⟩ := id hB
      have hu := userCycle_of_sail I hI inv a0 a1 a2 a3 b0 b1 b2 b3 j hj p s' hInv.2 hc hel
      rcases hStep p s' hB hu with hB' | hf
      · exact .inl ⟨hQuietCyc k p s' hq hB hu, hB', hGcyc k p s' hg hB hu hR⟩
      · exact .inr (.inl ⟨hf.1, hf.2, hGcyc k p s' hg hB hu hR⟩)
    · exact .inr (.inr hel)
  · intro k p t s' k' ⟨hq, hB, hg⟩ he hev hR
    obtain ⟨hv', hq'⟩ := resume_quiet L (hEntryQ k p t hq hB he) (hNoSvc p t hB he)
      (hNoEmu k p t hB he) hev
    exact .inl ⟨hq', hRes k p t s' k' hB he hev hv' hR, hGres k p t s' k' hg hB he hev hv' hR⟩

/-- **`hHostCyc`, proved** (Route A). A body cycle keeps the host configuration: the rebuild frame
(`next_agree`, from the cycle's `Start` and the word's `hav`) keeps every translation-control
location, so `HCR_EL2` and `SCR_EL3` are unchanged and, `cfgAt` being defined at the start (the
Ready fetch), so is the EL0 regime (`regime_of_tc`). -/
private theorem hostCfg_cycle (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64)
    (g0 : Rs)
    (hav35 : ∀ k : Nat, k < 35 → FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k)) :
    ∀ p s', BodyXV I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → UserCycle real inv p s' →
      BodyX I hI inv X a0 a1 a2 a3 b0 b1 b2 b3 base g0 s' → HostCfg (seeReset s') := by
  rintro p s' ⟨⟨k, hk, -, hInv, -⟩, hh, htge, hirq⟩ hc -
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k p hInv.2
  have hag := next_agree B (hav35 k hk) hc
  have hcfg : ∃ c0, Translate.cfgAt (seeReset p) (seeReset p).regs._PC = some c0 := by
    obtain ⟨c0, acc0, H, -⟩ := hInv.2
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c0, hc0⟩ := hcfg
  obtain ⟨hreg, hhcr, hscr⟩ :=
    IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc0 hag
  refine ⟨hreg ▸ hh, ?_, ?_⟩
  · change ArmFull.Functions._get_HCR_EL2_Type_TGE ((seeReset s').regs.bank_BitVec_64 .HCR_EL2) = _
    rw [hhcr]
    exact htge
  · change ArmFull.Functions._get_SCR_EL3_Type_IRQ ((seeReset s').regs.bank_BitVec_64 .SCR_EL3) = _
    rw [hscr]
    exact hirq

/-- The card's 34 non-final words are not `ERET`. -/
theorem words_noEret : ∀ k : Nat, k + 1 < 35 → (words k).extractLsb' 12 20 ≠ eretTop := by
  have h : ∀ k : Nat, k < 34 → (words k).extractLsb' 12 20 ≠ eretTop := by decide
  exact fun k hk => h k (by omega)

include hS4 in
/-- **`hexit`, proved** (surge `Exit.card_exit_hcr`): at a body word under `RouteQuiet`, a model
cycle ending above EL0 is an interrupt entry that keeps `HCR_EL2`. -/
theorem exit_of_body (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs) :
    ∀ p t, Body I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      IsaWitness.Release.Export.CardExitHcr.RouteQuiet (seeReset p).regs →
      OSWitness.Machine.SailCycleV42 real p t → t.regs.PSTATE.EL ≠ 0#2 →
      ∃ cls, InterruptOutcome cls (seeReset p) t ∧
        ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get (seeReset p).regs := by
  rintro p t ⟨k, hk, -, hInv⟩ hr hc hel
  obtain ⟨cls, -, hint, hhcr⟩ := Exit.card_exit_hcr I hI inv a0 a1 a2 a3 b0 b1 b2 b3 g0
    hS4 k hk p t hInv hr hc hel
  exact ⟨cls, hint, hhcr⟩

include hS4 in
/-- **`hlow` and `hkind`, proved** (surge `Exit.card_exit_irq`): from a body word under the host
configuration (`TGE = 1` gives `RouteQuiet`, `SCR_EL3.IRQ = 0`), an entry is a physical IRQ, not
to EL3, at vector offset `0x80` (PC bits [8:7] = 1, so not synchronous). -/
theorem irq_of_bodyV (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs) :
    ∀ p t, BodyV I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      t.regs.PSTATE.EL ≠ 3#2 ∧ (entryOf p t).kind ≠ .sync := by
  rintro p t ⟨⟨k, hk, -, hInv⟩, -, htge, hirq⟩ ⟨hc, -, hel⟩
  obtain ⟨el, rec, -, -, hElT, -, h3, hbits, -⟩ := Exit.card_exit_irq I hI inv
    a0 a1 a2 a3 b0 b1 b2 b3 g0 hS4 k hk p t hInv (Or.inl htge) hc hel
  refine ⟨hElT ▸ h3 hirq, ?_⟩
  rw [OSWitness.Standard.entryOf_kind_irq hbits]
  exact fun h => nomatch h

include hCL hS4 hP hClean hDraws in
/-- **J6'X.** The lessThanBit card at the v1 Linux deployment over `card_stepSafeR` with the image
`XView` in J (scope: VHE host, D-VHE). VACUOUS until the Doug package and NOT citable (its module is
a `defs` row): `hRes`/`hEnv` are refutable until the Doug package / R2. Discharged in the proof: the
card's rebuild (`card_stepSafeR`), `hHostCyc` (`hostCfg_cycle`), `hEntryQ` (`entryQ_of_route`),
`hexit` (`exit_of_body`), `hlow`/`hkind` (`irq_of_bodyV`, surge `Exit`; the signed model has no
pending physical FIQ/SError, and real EL3 excursions are the Doug fidelity item "EL3 transparent to
EL0"), `hNoSvc`/`hNoEmu` (`noEmu_of_kind`), `hw` (`words_noEret`), `hNv`/`hX`/`hldpv` (inside
sve-byte's `card_stepSafeW`), `hQuietCyc` (`quietCyc_of_frameLow` over `body_read_frame`, low half;
`LinuxQuiet.low` puts the rseq field there).
Inputs, by class:
* trusted: `hSingle`, `hTrust` (plain `Trust` at `linuxOS`, after spine A); the view is
  `seqViewSound`;
* static, closed at `inv := fullInventory` by sve-byte's `Hav.hav_all`/`Hav.hav_ret` (`card_v1F`):
  `hav`, `hav_ret`, `hinv`; entry: `hx` (x30 below `2^55`), `hout`;
* REFUTABLE TODAY, Doug package: `hRes` (resume re-establishes `BodyXV`: Resume-in-event, residency,
  D-VHE item (5), NS IRQ routing), `hEnv` (residency: an env step may unmap an object page or the
  code mid-body);
* entry (index-scoped, in the conclusion): the line starts at any own-step boundary `i0` where
  `LinuxQuiet ∧ BodyXV` hold (the thread's call of the card, mid-run; surge's `h0_of_entry` gives
  `BodyXV` from `CardEntry`). Nothing is asked at launch. The `i0` hypotheses are about the VIEW
  state `prevState x main ys i0` (of the chosen view `ys`): only its `userSide` is the run's; its
  system part (host configuration, `Ready`'s translation and S3 facts) comes from the launch and the
  OS laws, which the citable corollary must supply (reviewer-2 a2). -/
theorem card_v1X {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {x : RealRun} {F : VA → Prop}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hav_ret : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words 34))
    (hinv : ∀ f, f ∉ ls64Forms → (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome →
      (inv f).isSome)
    (hRes : ∀ k p t s' k', BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1
        a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
          BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base g0 s')
    (hEnv : ∀ {k s k' p}, LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s k' p →
      LinuxQuiet (tidOf main) F k' (userSide p) ∧
          BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base g0 p)
    (hSingle : ExecSingleThread (linuxOS vvar vdso fa) D main)
    (hTrust : TrustV0 (linuxOS vvar vdso fa) real D tidOf main) (hx' : D.Executes x) :
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      LaunchK (linuxOS vvar vdso fa) tidOf main x k0 ∧
          ys.map userSide = (x.states main).map userSide ∧
      ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
      ∀ i0 s0 kE, prevState x main ys i0 = some s0 → ks[i0]? = some kE →
        LinuxQuiet (tidOf main) F kE (userSide s0) →
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base g0 s0 →
      ∀ i, i0 ≤ i → i ≤ ys.length →
        (∀ j, i0 ≤ j → j < i →
          NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
        (∀ j, i0 ≤ j → j < i → NoStopAt (fun _ s => (s.regs._PC = g0.x30 ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨ s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
        ∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (LinuxQuiet (tidOf main) F k (userSide s) ∧
              BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2
              b3 base g0 s) ∨
            ((s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨
              s.regs.PSTATE.EL ≠ 0#2) := by
  have hv : SeqViewV1 (linuxOS vvar vdso fa) real D tidOf main x :=
    seqViewSound (linuxOS vvar vdso fa) real D tidOf main hSingle hTrust x hx'
  have hav35 : ∀ k : Nat, k < 35 →
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k) := by
    intro k hk
    by_cases h34 : k + 1 < 35
    · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav k h34)
    · have : k = 34 := by omega
      subst this
      exact hav_ret
  have hkind : ∀ p t, BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t → (entryOf p t).kind ≠ .sync :=
    fun p t ⟨⟨k, hk, hpc, hInv, _⟩, hh⟩ hE =>
      (irq_of_bodyV I hI inv hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t ⟨⟨k, hk, hpc, hInv⟩, hh⟩ hE).2
  have hbody : ∀ p, BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0
      b1 b2 b3 base g0 p → BodyV I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p := by
    rintro p ⟨⟨k, hk, hpc, hInv, -⟩, hh⟩
    exact ⟨⟨k, hk, hpc, hInv⟩, hh⟩
  exact card_joinX I hI inv (OSWitness.Standard.linuxQuietLaws_spine vvar vdso fa (tidOf main) F)
    (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3)
    a0 a1 a2 a3 b0 b1 b2 b3 base g0
    (card_stepSafeW I hI inv hCL hS4 hP hClean hDraws
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx hav words_noEret hinv)
    (hostCfg_cycle I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2
        b3 base g0 hav35)
    (quietCyc_of_frameLow I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0
      b1 b2 b3 base g0 (fun k s t hk hInv hX hc => body_read_frame I hI inv hCL hS4 hP hClean
        hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s t hk (hav35 k hk) hInv hX hc))
    (fun k p t hq hB hE => entryQ_of_route I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0
      (exit_of_body I hI inv hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0)
      (fun p t hB hE => (irq_of_bodyV I hI inv hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t hB hE).1)
      k p t hq (hbody p hB) hE)
    (fun p t hB hE hs => absurd hs (hkind p t hB hE))
    (fun _ p t hB hE => noEmu_of_kind (hkind p t hB hE)) hRes hEnv hv

include hCL hS4 hP hClean hDraws in
/-- **J6'F.** `card_v1X` at `inv := fullInventory`, the static inputs closed by sve-byte's `Hav`
(`hav_all`, `hav_ret`; `hinv` by reflexivity). NOT citable (defs row; `hRes`/`hEnv` pending R3/R4,
the entry index's view-state facts pending the corollary). -/
theorem card_v1F {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {x : RealRun} {F : VA → Prop}
    (hfull : inv = Words.invNoLs64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (hRes : ∀ k p t s' k', BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1
        a2 a3 b0 b1 b2 b3 base g0 p → EntryStep real p t →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
          BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base g0 s')
    (hEnv : ∀ {k s k' p}, LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s k' p →
      LinuxQuiet (tidOf main) F k' (userSide p) ∧
          BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base g0 p)
    (hSingle : ExecSingleThread (linuxOS vvar vdso fa) D main)
    (hTrust : TrustV0 (linuxOS vvar vdso fa) real D tidOf main) (hx' : D.Executes x) :
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      LaunchK (linuxOS vvar vdso fa) tidOf main x k0 ∧
          ys.map userSide = (x.states main).map userSide ∧
      ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
      ∀ i0 s0 kE, prevState x main ys i0 = some s0 → ks[i0]? = some kE →
        LinuxQuiet (tidOf main) F kE (userSide s0) →
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
          base g0 s0 →
      ∀ i, i0 ≤ i → i ≤ ys.length →
        (∀ j, i0 ≤ j → j < i →
          NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
        (∀ j, i0 ≤ j → j < i → NoStopAt (fun _ s => (s.regs._PC = g0.x30 ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨ s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
        ∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (LinuxQuiet (tidOf main) F k (userSide s) ∧
              BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2
              b3 base g0 s) ∨
            ((s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s) ∨
              s.regs.PSTATE.EL ≠ 0#2) := by
  subst hfull
  exact card_v1X I hI _ hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx
    (fun k hk => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k hk))
    (Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret) Words.invNoLs64_of_full hRes hEnv
    hSingle hTrust hx'

/-- `RseqCsIsolated` reads only the fields `V1RseqIso.IsoFields` keeps. -/
private theorem rseqCsIsolated_of_isoV {tid : Nat} {k k' : OSWitness.Linux.LinuxK}
    (h : OSWitness.Standard.V1RseqIso.IsoFields k k') (hi : RseqCsIsolated tid k) :
    RseqCsIsolated tid k' := by
  obtain ⟨hr, hg, hs, ho⟩ := h
  intro a ha i hi8
  rw [hr] at ha
  have hv : OSWitness.Linux.VvarByte k' = OSWitness.Linux.VvarByte k := by
    funext va; simp only [OSWitness.Linux.VvarByte, hg]
  rw [hv, hs, ho]
  exact hi a ha i hi8

/-- An env chain keeps the registers (copy of `EnvJoin.envChain_regs`, needed before it). -/
private theorem envChain_regsJ {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {k k' : O.K} {s p : State} (h : EnvChain O D tid k s k' p) : 
    IsaWitness.Release.Export.SvebEnvRebuild.SamePend s.regs p.regs := by
  induction h with
  | done h => exact .of_eq h.1.symm
  | env h1 _ hq _ _ ih =>
    exact (IsaWitness.Release.Export.SvebEnvRebuild.SamePend.of_eq (hq.trans h1.1.symm)).trans ih
  | arrive h1 ha _ ih =>
    obtain ⟨i, rfl⟩ := ha
    exact ((IsaWitness.Release.Export.SvebEnvRebuild.SamePend.of_eq h1.1.symm).trans ⟨some i, rfl⟩).trans ih

/-- The window is downward closed. -/
private theorem inWindow_mono {x : RealRun} {main : Nat} {ys : List State} {i0 : Nat}
    {ret : BitVec 64} {i i' : Nat} (h : InWindow x main ys i0 ret i) (h0 : i0 ≤ i') (h1 : i' ≤ i) :
    InWindow x main ys i0 ret i' :=
  ⟨h0, fun j sj hj hj' => h.2 j sj hj (by omega)⟩

include hCL hS4 hP hClean hDraws in
/-- The induction uses just the indexed window and its length. -/
theorem card_viewT {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop}
    (base lb : BitVec 64)
    (img : IsaWitness.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64)
    (hRes : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) k p t s' k',
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s')
    (hEnv : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) {k s kp p},
      LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 p ∧ ResidentX base g0.x0 g0.x1 p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p) ∧
        LinuxQuiet (tidOf main) F kp (userSide p)) →
      LinuxQuiet (tidOf main) F kp (userSide p) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p)
    (Gx : State → OSWitness.Linux.LinuxK → OSWitness.Linux.LinuxK → State → Prop)
    (hGx0 : ∀ s0 kE pa pb, CardEntryS base pa pb s0 → Gx s0 kE kE s0)
    (hGxcyc : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE k p s', Gx s0 kE k p →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → UserCycle real inv p s' →
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        Translate.el0ReadByte? s' x = Translate.el0ReadByte? p x) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      Gx s0 kE k s')
    (hGxres : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE k p t s' k', Gx s0 kE k p →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? p x) →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      Gx s0 kE k' s')
    (hGxenv : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE {k s kp p},
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s → Gx s0 kE k s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 p ∧ ResidentX base g0.x0 g0.x1 p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
      Gx s0 kE kp p)
    (sealOff : Nat)
    (x : RealRun) (ys : List State) (ks : List (linuxOS vvar vdso fa).K)
    (hlen : ks.length = ys.length + 1)
    (hT : TrustVBody vvar vdso fa real D tidOf main F base lb img sealOff x ys ks) :
      ∀ (i0 : Nat) (s0 : State) (kE : (linuxOS vvar vdso fa).K)
        (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
        prevState x main ys i0 = some s0 → ks[i0]? = some kE → s0.regs.PSTATE.EL = 0#2 →
        CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
        Sealed lb sealOff (userSide s0) →
        (∀ va, InFc base pa pb va → F va) →
      ∀ i, InWindow x main ys i0 ret i → i ≤ ys.length →
        (∀ j, i0 ≤ j → j < i →
          NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
        (∀ j, i0 ≤ j → j < i → NoStopAt (fun k s => (s.regs._PC = ret ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s ∧ Gx s0 kE k s) ∨
          s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
        (∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (LinuxQuiet (tidOf main) F k (userSide s) ∧
            BodyXV I hI inv (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
              base (track s0.regs.gpr) s) ∨
          ((s.regs._PC = ret ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s ∧
            Gx s0 kE k s) ∨ s.regs.PSTATE.EL ≠ 0#2)) ∧
        (∀ j s s' k k' kp p, i0 ≤ j → j < i → prevState x main ys j = some s →
          ys[j]? = some s' → ks[j]? = some k → ks[j + 1]? = some k' →
          EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
          (p.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
            ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
          SailCycleV42 real p s' → p.regs.PSTATE.EL = 0#2 → s'.regs.PSTATE.EL = 0#2 →
          ∀ y : BitVec 64, y.getLsbD 55 = false →
            Translate.el0ReadByte? s' y = Translate.el0ReadByte? p y) := by
  subst hfull
  intro i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i hwin hi hnb hns
  obtain ⟨hQ, hWin, hOwn⟩ := hT i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hel0 hU hSeal
  have hS0 : CardEntryS base pa pb s0 :=
    (hWin i0 s0 ⟨Nat.le_refl _, fun _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩ hs0 hel0).1
  have hB0 := bodyXV_of_entry I hI _ hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base pa pb
    ret lb img s0 hU hS0 hel0 (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub
    Words.invNoLs64_of_full
  have hi0 : i0 ≤ i := hwin.1
  have hout : ¬ InLine base 35 ret := hU.retLine
  have hx : ret.toNat < 2 ^ 55 := hU.retLow
  have e0 : (track s0.regs.gpr).x0 = pa := hU.x0
  have e1 : (track s0.regs.gpr).x1 = pb := hU.x1
  have e30 : (track s0.regs.gpr).x30 = ret := hU.x30
  subst e0 e1 e30
  have havN : ∀ k : Nat, k + 1 < 35 → FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs) (words k) :=
    fun k hk => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k hk)
  have hav35 : ∀ k : Nat, k < 35 → FormAvoidsOkPL @scallPT userPcall
      Words.invNoLs64 rebuildAvoid (words k) := by
    intro k hk
    by_cases h34 : k + 1 < 35
    · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (havN k h34)
    · have : k = 34 := by omega
      subst this
      exact Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret
  have hGs0 := hGx0 s0 kE _ _ hS0
  generalize track s0.regs.gpr = g0 at *
  have hkind : ∀ p t, BodyXV I hI Words.invNoLs64
      (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (entryOf p t).kind ≠ .sync :=
    fun p t ⟨⟨k, hk, hpc, hInv, _⟩, hh⟩ hE =>
      (irq_of_bodyV I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t ⟨⟨k, hk, hpc, hInv⟩, hh⟩ hE).2
  have hbody : ∀ p, BodyXV I hI Words.invNoLs64
      (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p →
      BodyV I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 base g0
        p := by
    rintro p ⟨⟨k, hk, hpc, hInv, -⟩, hh⟩
    exact ⟨⟨k, hk, hpc, hInv⟩, hh⟩
  have hrf : ∀ p s', BodyXV I hI Words.invNoLs64
      (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3 base g0 p →
      UserCycle real Words.invNoLs64 p s' →
      ∀ y : BitVec 64, y.getLsbD 55 = false →
        Translate.el0ReadByte? s' y = Translate.el0ReadByte? p y := by
    rintro p s' ⟨⟨k, hk, -, hInv, hX⟩, -⟩ hc y hy
    exact body_read_frame I hI _ hCL hS4 hP hClean hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2
      b3 g0 k p s' hk (hav35 k hk) hInv hX hc y hy
  have hentry := entryMem_of_route I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 base g0
    (exit_of_body I hI Words.invNoLs64 hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0)
    (fun p t hB hE =>
      (irq_of_bodyV I hI Words.invNoLs64 hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t hB hE).1)
  have hline : ∀ iE, i0 ≤ iE → iE ≤ i → ∀ s k, prevState x main ys iE = some s →
      ks[iE]? = some k →
      (LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI Words.invNoLs64 (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3
          b0 b1 b2 b3 base g0 s ∧ (RseqCsIsolated (tidOf main) k ∧ Gx s0 kE k s)) ∨
      ((s.regs._PC = g0.x30 ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 g0 s ∧
        (RseqCsIsolated (tidOf main) k ∧ Gx s0 kE k s)) ∨ s.regs.PSTATE.EL ≠ 0#2) :=
    fun iE h1 h2 s k hsi hki =>
    card_lineX I hI _ (OSWitness.Standard.linuxQuietLaws_spine vvar vdso fa (tidOf main) F)
    (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3 base g0
    (card_stepSafeW I hI _ hCL hS4 hP hClean hDraws
      a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx havN words_noEret Words.invNoLs64_of_full)
    (hostCfg_cycle I hI _ (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2
        b3 base g0 hav35)
    (quietCyc_of_frameLow I hI _ (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0
      b1 b2 b3 base g0 (fun k s t hk hInv hX hc => body_read_frame I hI _ hCL hS4 hP hClean
        hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s t hk (hav35 k hk) hInv hX hc))
    (fun k p t hq hB hE => entryQ_of_route I hI _ a0 a1 a2 a3 b0 b1 b2 b3 base g0
      (exit_of_body I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0)
      (fun p t hB hE => (irq_of_bodyV I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t hB hE).1)
      k p t hq (hbody p hB) hE)
    (fun p t hB hE hs => absurd hs (hkind p t hB hE))
    (fun _ p t hB hE => noEmu_of_kind (hkind p t hB hE))
    _ (fun s' => s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧
      ResidentX base g0.x0 g0.x1 s')
    (fun k p t s' k' hB he hev hv hR =>
      hRes a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR)
    (fun k s => RseqCsIsolated (tidOf main) k ∧ Gx s0 kE k s)
    (fun ⟨hq, hB, hiso, _⟩ he hP => hEnv a0 a1 a2 a3 b0 b1 b2 b3 g0 ⟨hq, hB⟩ he hFc
      (fun hel => ⟨(hP hel).1, (hP hel).2.1, (hP hel).2.2, (quiet_envChain he hq hiso).1⟩))
    (fun _ p s' ⟨hiso, hg⟩ hB hu hR =>
      ⟨hiso, hGxcyc a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE _ p s' hg hB hu (hrf p s' hB hu) hR⟩)
    (fun _ p t s' k' ⟨hiso, hg⟩ hB he hev hv hR => ⟨rseqCsIsolated_of_isoV
      (OSWitness.Standard.V1RseqIso.linuxOS_event_resume_iso
        (fun h => absurd h (hkind _ _ hB he)) hev) hiso,
      hGxres a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE _ p t s' k' hg hB he (hentry p t (hbody p hB) he)
        hev hv hFc hR⟩)
    (fun ⟨hq, hB, hiso, hg⟩ he hP => ⟨(quiet_envChain he hq hiso).2,
      hGxenv a0 a1 a2 a3 b0 b1 b2 b3 g0 s0 kE hB hg he hP⟩) hlen
    (fun j s s' k k' h1 h2 hs hy hk hk' =>
      ⟨hOwn j s s' k k' h1 (inWindow_mono hwin (by omega) (by omega)) hs hy hk hk',
        fun hel => hWin (j + 1) s' (inWindow_mono hwin (by omega) (by omega)) hy hel⟩)
    hs0 hkE (hQ kE hkE).1 hB0 ⟨(hQ kE hkE).2, hGs0⟩ h1 (by omega)
    (fun j j1 j2 => hnb j j1 (by omega))
    (fun j j1 j2 s k hs hk hst => hns j j1 (by omega) s k hs hk
      (hst.imp (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) id)) s k hsi hki
  refine ⟨fun s k hsi hki => ?_, fun j s s' k k' kp p h1 h2 hs hy hk hk' hc hPp hcyc hel hel' => ?_⟩
  · rcases hline i hi0 (Nat.le_refl _) s k hsi hki with ⟨hq, hB, -⟩ | h | h
    · exact .inl ⟨hq, hB⟩
    · exact .inr (.inl ⟨h.1, h.2.1, h.2.2.2⟩)
    · exact .inr (.inr h)
  · obtain ⟨_, hreg⟩ := envChain_regsJ hc
    have hsel : s.regs.PSTATE.EL = 0#2 := by rw [hreg] at hel; exact hel
    rcases hline j h1 (by omega) s k hs hk with ⟨hq, hB, hiso, -⟩ | ⟨hpc, -⟩ | hne
    · have hBp := (hEnv a0 a1 a2 a3 b0 b1 b2 b3 g0 ⟨hq, hB⟩ hc hFc
        (fun hel => ⟨(hPp hel).1, (hPp hel).2.1, (hPp hel).2.2,
          (quiet_envChain hc hq hiso).1⟩)).2
      obtain ⟨⟨m, hm, -, hInv, -⟩, -⟩ := id hBp
      exact hrf p s' hBp (userCycle_of_sail I hI _ a0 a1 a2 a3 b0 b1 b2 b3 m hm p s' hInv.2 hcyc
        hel')
    · exact absurd ⟨hsel, hpc⟩ (hwin.2 j s h1 h2 hs)
    · exact absurd hsel hne

include hCL hS4 hP hClean hDraws in
/-- **J6'T, the card from `TrustV`.** For every execution of the v1 Linux deployment, the view
`TrustV` gives (one existential; `trustV_seqView`: it is a `SeqViewV1` view) satisfies: at every
card entry, an EL0 view state `s0` at own-step boundary `i0` whose user side (the run's: `hys`)
satisfies `CardEntryU`, the line holds (`LinuxQuiet ∧ BodyXV` with `g0 := track s0.regs.gpr`, so
`g0.x0/x1/x30 = pa/pb/ret`) or has returned or left EL0 at every boundary `i` of the card window
reached before the first block and the first stop.
Discharged: everything `card_v1X` discharges; the entry's `BodyXV` (surge `bodyXV_of_entry`, its
system half from `TrustV`'s window clause at `i0`), the entry's `LinuxQuiet` (`TrustV`), `hout`/`hx`
(`CardEntryU.retLine/retLow`), the inventory facts at `inv = invNoLs64` (the card fetches no LS64
form: `Words.form_noLs64`). `Trust`/`hSingle` are gone: `TrustV` carries the view.
Inputs, by class: trusted `hTV` (deployment premise `TrustV`); OPEN, B1/B2: `hRes` (resume
re-establishes `BodyXV`; its target's system half is `TrustV`'s), `hEnv` (an env chain keeps the
line; its endpoint's system half, view on `F` and quietness are `TrustV`'s `OwnStepW`). Both are
stated for every `g0` and object values.
The EL0 hypothesis at `i0` is about the view state; the run fixes only its user side. Scope:
POST-SEAL entries only (`Sealed` at `s0`, a run fact; Doug option A). -/
theorem card_v1T {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop}
    {L : RealRun → (linuxOS vvar vdso fa).K → List State → List (linuxOS vvar vdso fa).K → Prop}
    (base lb : BitVec 64)
    (img : IsaWitness.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64)
    (hRes : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) k p t s' k',
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s')
    (hEnv : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) {k s kp p},
      LinuxQuiet (tidOf main) F k (userSide s) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 p ∧ ResidentX base g0.x0 g0.x1 p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p) ∧
        LinuxQuiet (tidOf main) F kp (userSide p)) →
      LinuxQuiet (tidOf main) F kp (userSide p) ∧
        BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p)
    (Gx : State → OSWitness.Linux.LinuxK → OSWitness.Linux.LinuxK → State → Prop)
    (hGx0 : ∀ s0 kE pa pb, CardEntryS base pa pb s0 → Gx s0 kE kE s0)
    (hGxcyc : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE k p s', Gx s0 kE k p →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → UserCycle real inv p s' →
      (∀ x : BitVec 64, x.getLsbD 55 = false →
        Translate.el0ReadByte? s' x = Translate.el0ReadByte? p x) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      Gx s0 kE k s')
    (hGxres : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE k p t s' k', Gx s0 kE k p →
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 p → EntryStep real p t →
      (∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? p x) →
      (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k') →
      ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s') →
      (∀ va, InFc base g0.x0 g0.x1 va → F va) →
      (s'.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') →
      Gx s0 kE k' s')
    (hGxenv : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) s0 kE {k s kp p},
      BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
        base g0 s → Gx s0 kE k s →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
      (p.regs.PSTATE.EL = 0#2 → CardEntryS base g0.x0 g0.x1 p ∧ ResidentX base g0.x0 g0.x1 p ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
      Gx s0 kE kp p)
    (sealOff : Nat)
    (hTV : TrustVP vvar vdso fa real D tidOf main F base lb img sealOff L)
    (x : RealRun) (hx' : D.Executes x) :
    ∃ (k0 : (linuxOS vvar vdso fa).K) (ys : List State) (ks : List (linuxOS vvar vdso fa).K),
      SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧ L x k0 ys ks ∧
      ∀ (i0 : Nat) (s0 : State) (kE : (linuxOS vvar vdso fa).K)
        (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
        prevState x main ys i0 = some s0 → ks[i0]? = some kE → s0.regs.PSTATE.EL = 0#2 →
        CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
        Sealed lb sealOff (userSide s0) →
        (∀ va, InFc base pa pb va → F va) →
      ∀ i, InWindow x main ys i0 ret i → i ≤ ys.length →
        (∀ j, i0 ≤ j → j < i →
          NoBlockAt (linuxOS vvar vdso fa) real D (tidOf main) x main ys ks j) →
        (∀ j, i0 ≤ j → j < i → NoStopAt (fun k s => (s.regs._PC = ret ∧
          Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s ∧ Gx s0 kE k s) ∨
          s.regs.PSTATE.EL ≠ 0#2) x main ys ks j) →
        (∀ s k, prevState x main ys i = some s → ks[i]? = some k →
          (LinuxQuiet (tidOf main) F k (userSide s) ∧
            BodyXV I hI inv (XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
              base (track s0.regs.gpr) s) ∨
          ((s.regs._PC = ret ∧ Final a0 a1 a2 a3 b0 b1 b2 b3 (track s0.regs.gpr) s ∧
            Gx s0 kE k s) ∨ s.regs.PSTATE.EL ≠ 0#2)) ∧
        (∀ j s s' k k' kp p, i0 ≤ j → j < i → prevState x main ys j = some s →
          ys[j]? = some s' → ks[j]? = some k → ks[j + 1]? = some k' →
          EnvChain (linuxOS vvar vdso fa) D (tidOf main) k s kp p →
          (p.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
            ViewKept (linuxOS vvar vdso fa) F k (userSide s) kp (userSide p)) →
          SailCycleV42 real p s' → p.regs.PSTATE.EL = 0#2 → s'.regs.PSTATE.EL = 0#2 →
          ∀ y : BitVec 64, y.getLsbD 55 = false →
            Translate.el0ReadByte? s' y = Translate.el0ReadByte? p y) := by
  obtain ⟨k0, ys, ks, hV, hLx, hT⟩ := hTV x hx'
  exact ⟨k0, ys, ks, hV, hLx, card_viewT I hI inv hCL hS4 hP hClean hDraws base lb img hfull
    hRes hEnv Gx hGx0 hGxcyc hGxres hGxenv sealOff x ys ks hV.2.2.1 hT⟩

end EntryQuiet

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
