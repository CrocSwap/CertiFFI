/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitR
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
public import CertiFFI.Card.Bridge.Release.Export.DrawsPure
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB

D2376 V3a-1b (sve-b): the card's exit classification over touched-byte residency, closed
(`card_exit_classify_at`, D2483). `ExitR.card_exit_irq_or_abort` leaves the case of an LDP
word (0, 1, 12, 15)
whose fetch bytes are EL0-fetchable but whose 16 load bytes are not all EL0-readable. Here that arm
is the LDP's own data abort (`LdpRes.card_ldp_ne0_exit`, irqwitness V2g): `el ∈ {1, 2}` with the
level routed at the cycle start, a DataAbort record, `ELR_ELx` = the PC, a synchronous vector slot,
HCR_EL2, the user registers and the EL0 configuration (`cfgAt`) kept, and the saved SPSR from the
entry's reads; or an IRQ/FIQ/SError entry.

Named difference from arm (B) (reviewer-2): the LDP arm does NOT state that the EL0 views are
kept. A crossing pair can set the access flag on its first page before the second faults. V3a-1b
and V3b do not need it: the card resumes through `EnvChain`, `InvR` is residency-free, and
residency at the resume is re-derived from the `EnvChain` (`codeLeafOK_of_envChain`, D2407).
The access-flag write of a crossing pair changes no `userMem` byte: the card's `ReadDescDisjoint`
(the hypothesis `hsep`, carried to the LDP cycle start: obligation V3b-AF) separates every
read-walk descriptor
from every EL0-readable PA.

The model witnesses exercise all three exits. `ExitRWitness.exitRB_hyps` uses the
IRQ-pending state `stQ`. `ExitRCert.armB` and `ExitRCert.armC` select the two faults at
word zero with the PC tied to the card base. Cite `card_exit_classify_at` to distinguish
the faults. The compatibility theorem `card_exit_classify` projects away both fetch
guards, so its two fault conclusions can overlap. Citation status is controlled by
`tools/card-interface.tsv`.

The LDP exit's extra inputs are card facts: the read/descriptor separation (`XView`'s
`ReadDescDisjoint`), the EL2&0 host (`HostCfg`), and the address bound `hlow` (the loads read
`x0 + 8 .. x0 + 40` or `x1 + 8 .. x1 + 40`, with `x0`, `x1` the entry's `pa`, `pb` by `track`,
below `2^55` by `XView`'s bounds); only these two parts of `XView` are assumed, NOT its object
bytes: those say the 32 bytes of each object are EL0-readable, which would make arm (C)
unreachable (linecert-fam, D2479). `CfgAtControlLocal` and `Undef.model .AccessDescriptor` purity
are closed isaw exports at the claim.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open CertiFFI.Card.Rules.Release.Export.CardExitHcr IsaWitness.Std.Exception IsaWitness.Std.Release
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.Progress
open IsaWitness.Forms.Impl.Forms.LoadStore

/-- An `LdpOffset` encoding determines its fields. -/
theorem fields_of_encode {x : LdpOffset.Fields} {w : BitVec 32} (hx : LdpOffset.encode x = w) :
    x = ⟨w.extractLsb' 31 1, w.extractLsb' 15 7, w.extractLsb' 10 5, w.extractLsb' 5 5,
      w.extractLsb' 0 5⟩ := by
  subst hx
  obtain ⟨a, b, c, d, e⟩ := x
  simp only [LdpOffset.encode, LdpOffset.Fields.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp +arith [hi]
    try omega

theorem pollCheck_sound {p : State} (h : pollCheck p = true) : Polled p := by
  unfold pollCheck at h
  split at h
  · rename_i r s hd
    split at h
    · rename_i s1 ht
      exact ⟨r, s, s1, hd, ht⟩
    · cases h
  · cases h

theorem FetchExitAt.not_data {k : Nat} {p t : State} (hf : FetchExitAt p t) :
    ¬ DataExitAt k p t := by
  intro hd
  have h := hd.1 0 (by decide)
  simp [hf.1] at h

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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
variable [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
variable
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
variable
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]

variable
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3CallSub.Facts]

/-- `x0` and `x1` are kept through the first 33 words (as in `CT0O3CO13b`, private there). -/
private theorem run_x0_x1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) :
    ∀ k < 33, (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x0 = g0.x0 ∧
      (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x1 = g0.x1
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    have ih := run_x0_x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega)
    have hstep : ∀ g : Rs,
        (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x0 = g.x0 ∧
        (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x1 = g.x1 := by
      intro g
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
      | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
      | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
      | 30 | 31 => exact ⟨rfl, rfl⟩
      | n + 32 => omega
    exact ⟨(hstep _).1.trans ih.1, (hstep _).2.trans ih.2⟩

private theorem f0 : ∀ x : LdpOffset.Fields, LdpOffset.encode x = words 0 → x = ldpF0 :=
  fun _ hx => by
    rw [fields_of_encode hx]; simp only [ldpF0, LdpOffset.Fields.mk.injEq]; decide
private theorem f1 : ∀ x : LdpOffset.Fields, LdpOffset.encode x = words 1 → x = ldpF1 :=
  fun _ hx => by
    rw [fields_of_encode hx]; simp only [ldpF1, LdpOffset.Fields.mk.injEq]; decide
private theorem f12 : ∀ x : LdpOffset.Fields, LdpOffset.encode x = words 12 → x = ldpF12 :=
  fun _ hx => by
    rw [fields_of_encode hx]; simp only [ldpF12, LdpOffset.Fields.mk.injEq]; decide
private theorem f15 : ∀ x : LdpOffset.Fields, LdpOffset.encode x = words 15 → x = ldpF15 :=
  fun _ hx => by
    rw [fields_of_encode hx]; simp only [ldpF15, LdpOffset.Fields.mk.injEq]; decide

private theorem off0 : LdpOffset.offset ldpF0 = BitVec.ofNat 64 8 := by decide
private theorem off1 : LdpOffset.offset ldpF1 = BitVec.ofNat 64 8 := by decide
private theorem off12 : LdpOffset.offset ldpF12 = BitVec.ofNat 64 24 := by decide
private theorem off15 : LdpOffset.offset ldpF15 = BitVec.ofNat 64 24 := by decide

/-- The LDP address bound at the card's LDP words: the loads read `x0 + 8 .. x0 + 40` or
`x1 + 8 .. x1 + 40`, below `2^55` by `XView`'s object bounds. -/
theorem ldp_low (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (r : Regs)
    (htr : track r.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k)
    (hL : k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15)
    (hbA : g0.x0.toNat + 40 ≤ 2 ^ 55) (hbB : g0.x1.toNat + 40 ≤ 2 ^ 55) :
    ∀ x : LdpOffset.Fields, LdpOffset.encode x = words k →
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn r + LdpOffset.offset x).toNat + 16 ≤
        2 ^ 55 := by
  intro x hx
  have hk : k < 33 := by omega
  have h0 : r.gpr[0] = g0.x0 := (congrArg Rs.x0 htr).trans (run_x0_x1 _ _ _ _ _ _ _ _ g0 k hk).1
  have h1 : r.gpr[1] = g0.x1 := (congrArg Rs.x1 htr).trans (run_x0_x1 _ _ _ _ _ _ _ _ g0 k hk).2
  have hgA : ∀ o : Nat, o ≤ 24 → (g0.x0 + BitVec.ofNat 64 o).toNat + 16 ≤ 2 ^ 55 := by
    intro o ho; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hgB : ∀ o : Nat, o ≤ 24 → (g0.x1 + BitVec.ofNat 64 o).toNat + 16 ≤ 2 ^ 55 := by
    intro o ho; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases hL with rfl | rfl | rfl | rfl
  · obtain rfl := f0 x hx
    rw [CertiFFI.Card.Rules.Release.Export.SvebM1b.rd64_of _ _ (by decide), off0]
    exact (show r.gpr[(1 : Nat)] = g0.x1 from h1) ▸ hgB 8 (by omega)
  · obtain rfl := f1 x hx
    rw [CertiFFI.Card.Rules.Release.Export.SvebM1b.rd64_of _ _ (by decide), off1]
    exact (show r.gpr[(0 : Nat)] = g0.x0 from h0) ▸ hgA 8 (by omega)
  · obtain rfl := f12 x hx
    rw [CertiFFI.Card.Rules.Release.Export.SvebM1b.rd64_of _ _ (by decide), off12]
    exact (show r.gpr[(0 : Nat)] = g0.x0 from h0) ▸ hgA 24 (by omega)
  · obtain rfl := f15 x hx
    rw [CertiFFI.Card.Rules.Release.Export.SvebM1b.rd64_of _ _ (by decide), off15]
    exact (show r.gpr[(1 : Nat)] = g0.x1 from h1) ▸ hgB 24 (by omega)

/-- D2483. Retain the fetch guard in both fault cases. On a nonresident
site the interrupt arm requires that the poll did not return false. -/
theorem card_exit_classify_at (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (p t : State)
    (hinv : InvR I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p)
    (hsep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset p))
    (hbA : g0.x0.toNat + 40 ≤ 2 ^ 55) (hbB : g0.x1.toNat + 40 ≤ 2 ^ 55)
    (hhost : HostCfg (seeReset p))
    (hroute : RouteQuiet (seeReset p).regs)
    (hc : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL ≠ 0#2) :
    ((TouchedRes k (seeReset p) ∨ ¬ Polled p) ∧
      (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
      (TouchedRes k (seeReset p) →
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs))) ∨
    FetchExitAt p t ∨ DataExitAt k p t := by
  obtain ⟨htr, hsys, hres⟩ := hinv
  obtain ⟨c0, acc, H, hcs, hwr, hrs, hfw, -, -, -, -, hal, -, -, hbt⟩ := id hsys
  -- the interrupt route wherever the touched bytes are resident
  have hready : TouchedRes k (seeReset p) →
      ∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs := fun hT =>
    Exit.exit_interrupt I hI inv a0 a1 a2 a3 b0 b1 b2 b3 hS4 k hk p t
      ((ready_iff I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p)).2
        ⟨hsys, hres hT⟩) hroute hc hel
  rcases H.tr with ⟨-, -, allOk⟩ | ⟨kk, lvl, hIn, -, allFault⟩
  · -- every fetch alternative mapped: the fetched word is `words k`, its 4 bytes EL0-fetchable
    obtain ⟨w, sF, hfw', hfi, hb⟩ :=
      CertiFFI.Card.Rules.Release.Export.CardFetchOk.fetch_mapped_of_allOk (H := H) (hal := hal)
        (allOk := allOk)
    by_cases hT : TouchedRes k (seeReset p)
    · obtain ⟨cls, hcls, hout, hhcr⟩ := hready hT
      exact .inl ⟨.inl hT, cls, hcls, hout, fun _ => hhcr⟩
    have hL : k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15 := by
      refine Classical.byContradiction fun hL => hT ⟨hb, ?_⟩
      split <;> simp_all
    -- an LDP word whose load bytes are not resident: the LDP's own data abort (V2g)
    have hword : fetchWord? (seeReset p) (seeReset p).regs._PC = some (words k) := by
      rw [hfw w sF hfi] at hfw'; exact hfw'
    have hw : words k ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.cardLdpWords := by
      rcases hL with rfl | rfl | rfl | rfl <;> decide
    have host : ∀ y c', Translate.cfgAt (seeReset p) y = some c' → c'.regime = .Regime_EL20 := by
      intro y c' hc'
      obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc'
      have h1 := hfc.regime
      rw [hhost.1] at h1
      exact (Option.some.inj h1).symm
    have hlow : ∀ x : LdpOffset.Fields, LdpOffset.encode x = words k →
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn (seeReset p).regs +
          LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55 := by
      exact ldp_low a0 a1 a2 a3 b0 b1 b2 b3 g0 k (seeReset p).regs htr hL hbA hbB
    rcases CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes.card_ldp_ne0_exit_poll I hI hCL hS4 H hcs hwr hrs hsep
        host hbt hal hword hw IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hlow hc
        hel with ⟨np, cls, hcls, hout⟩ | habort
    · exact .inl ⟨.inr np, cls, hcls, hout, fun hT' => absurd hT' hT⟩
    · exact .inr (.inr ⟨hb, hL, hT, habort⟩)
  · -- every fetch alternative faults: an interrupt or the fetch's own abort (V2f)
    rcases CertiFFI.Card.Rules.Release.Export.CardFetchAbortExit.el_ne0_fetchAbort_exit_poll (H := H)
        (hCfg := hcs) (wr := hwr) (hS := hrs) (hal := hal) (hall := ⟨kk, lvl, allFault⟩)
        (hrun := hc) (hel := hel) with ⟨np, cls, hcls, hout⟩ | habort
    · exact .inl ⟨.inr np, cls, hcls, hout, fun hT => (hready hT).choose_spec.2.2⟩
    · refine .inr (.inl ⟨?_, habort⟩)
      have ha : Translate.accessOf acc true = fetchAccess :=
        IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc
      rw [ha] at allFault
      unfold Translate.el0FetchPA?
      rw [hIn.cfg]
      change (Translate.okResult (Translate.translate c0 (Translate.memOf (seeReset p))
        fetchAccess (seeReset p).regs._PC)).bind _ = none
      -- Reduce on constructors to avoid private match equations from OSWitness.
      generalize he : Translate.translate c0 (Translate.memOf (seeReset p)) fetchAccess
        (seeReset p).regs._PC = result at allFault ⊢
      obtain ⟨_, _, alts, _⟩ := result
      rcases alts with _ | ⟨⟨o, upd⟩, rest⟩
      · rfl
      rcases o with ⟨pa, a, g, gp⟩ | ⟨k, l⟩
      · have bad := allFault _ List.mem_cons_self
        cases bad
      · cases rest <;> rfl

/-- **D2376 V3a-1b: the card's exit classification, closed.** At body index `k` under `InvR`,
`ReadDescDisjoint`, the object bounds and `HostCfg`, with `RouteQuiet`, a model cycle from
`seeReset p` ending above EL0 is an
interrupt entry (keeping HCR_EL2 where the touched bytes are resident), the fetch's own instruction
abort, or (at an LDP word whose load bytes are not resident) the LDP's own data abort. -/
theorem card_exit_classify (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (p t : State)
    (hinv : InvR I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p)
    (hsep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset p))
    (hbA : g0.x0.toNat + 40 ≤ 2 ^ 55) (hbB : g0.x1.toNat + 40 ≤ 2 ^ 55)
    (hhost : HostCfg (seeReset p))
    (hroute : RouteQuiet (seeReset p).regs)
    (hc : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL ≠ 0#2) :
    (∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
      (TouchedRes k (seeReset p) →
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs)) ∨
    (∃ (el : BitVec 2), (el = 1#2 ∨ el = 2#2) ∧ t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (elrOf el) = (seeReset p).regs._PC ∧
      t.regs._PC.extractLsb' 7 2 = 0#2 ∧
      Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs ∧
      projRegs t = projRegs (seeReset p) ∧
      (Translate.runVal (TranslationRegime EL0) (seeReset p) = some .Regime_EL20 →
        ∀ x, Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset p) x ∧
          Translate.el0FetchPA? t x = Translate.el0FetchPA? (seeReset p) x) ∧
      ∃ (q0 : State) (q : EntryQ) (d : EntryDraws) (rec : ExceptionRecord),
        q.Reads el rec 0 q0 ∧ t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        q0.regs.PSTATE.BTYPE = (seeReset p).regs.PSTATE.BTYPE ∧
        q0.regs.PSTATE.nRW = (seeReset p).regs.PSTATE.nRW ∧
        q0.regs.FeatureImpl = (seeReset p).regs.FeatureImpl ∧
        el = IsaWitness.Std.Exception.abortTarget (IsaWitness.Std.Regime.el2Enabled q0).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false ∧
        el = IsaWitness.Std.Exception.abortTarget
          (IsaWitness.Std.Regime.el2Enabled (seeReset p)).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false) ∨
    ((k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15) ∧ ¬ TouchedRes k (seeReset p) ∧
      ∃ (el : BitVec 2) (rec : ExceptionRecord), (el = 1#2 ∨ el = 2#2) ∧
        rec.exceptype = .Exception_DataAbort ∧ t.regs.PSTATE.EL = el ∧
        el = IsaWitness.Std.Exception.abortTarget
          (IsaWitness.Std.Regime.el2Enabled (seeReset p)).1
          ((Register.HCR_EL2.get (seeReset p).regs).getLsbD 27) false ∧
        t.regs.bank_BitVec_64 (elrOf el) = (seeReset p).regs._PC ∧
        t.regs._PC.extractLsb' 7 2 = 0#2 ∧
        Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs ∧
        projRegs t = projRegs (seeReset p) ∧
        (∀ va, Translate.cfgAt t va = Translate.cfgAt (seeReset p) va) ∧
        ∃ (q0 : State) (q : EntryQ) (d : EntryDraws),
          q.Reads el rec 0 q0 ∧ t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
          q0.regs.PSTATE.BTYPE = (seeReset p).regs.PSTATE.BTYPE ∧
          q0.regs.PSTATE.nRW = (seeReset p).regs.PSTATE.nRW ∧
          q0.regs.FeatureImpl = (seeReset p).regs.FeatureImpl) := by
  rcases card_exit_classify_at I hI inv a0 a1 a2 a3 b0 b1 b2 b3 g0 hCL hS4 k hk p t
      hinv hsep hbA hbB hhost hroute hc hel with a | b | c
  · exact .inl a.2
  · exact .inr (.inl b.2)
  · exact .inr (.inr c.2)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRB
