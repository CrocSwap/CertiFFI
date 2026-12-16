/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Progress
public import IsaWitness.Release.Export.CardExitHcr
/-!
# CertiFFI.Generic.Card.LessThanBit.Exit

E1' card adapter (surge; for the join's `hEntryQ`, l6-prove E3 `entryQ_of_route`'s `hexit`). At
body index `k`, a model cycle from `seeReset p` that ends above EL0 is an IRQ/FIQ/SError entry
that keeps HCR_EL2, given `RouteQuiet` (QuietPend's routing half; an explicit input, carried or
OPEN) at `seeReset p`. The word side is `Ready k`'s: the S3 bundle, the code word, PC alignment,
and `FormRunOkAt` from the word's arm (`formOk_of_ready`: the same dispatch as `progress`). No
`QuietPend` (a pending-but-masked interrupt does not block the card). The cycle is stated as
`__TopLevel (seeReset p) = .ok () t`, which is `SailCycleV42 real p t` unfolded.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.Release.Export.CardExitHcr
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Generic.Card.LessThanBit.Exit
open CertiFFI.Generic.Card.LessThanBit CertiFFI.Generic.Card.LessThanBit.Progress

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

theorem nonRaiser_words : ∀ k, k < 35 → NonRaiserWord (words k) = true := by decide +kernel

/-- `FormRunOkAt` for the body word at index `k`, from the S3 bundle and the `Site` (the arm
dispatch of `progress`). -/
theorem formOk_of_ready (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (u : State)
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 k u) : FormRunOkAt real inv u (words k) := by
  have hpure : (Undef.model ModelGen.AccessDescriptor).Pure :=
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
  revert hsite
  match k, hk with
  | 0, _ => intro hsite; exact (ldp_arm I hI hS4 H (words 0) (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩))
  | 1, _ => intro hsite; exact (ldp_arm I hI hS4 H (words 1) (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩))
  | 2, _ => intro hsite; exact (arm2 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 3, _ => intro hsite; exact (arm3 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 4, _ => intro hsite; exact (arm4 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 5, _ => intro hsite; exact (arm5 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 6, _ => intro hsite; exact (arm6 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 7, _ => intro hsite; exact (arm7 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 8, _ => intro hsite; exact (arm8 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 9, _ => intro hsite; exact (arm9 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 10, _ => intro hsite; exact (arm10 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 11, _ => intro hsite; exact (arm11 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 12, _ => intro hsite; exact (ldp_arm I hI hS4 H (words 12) (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩))
  | 13, _ => intro hsite; exact (arm13 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 14, _ => intro hsite; exact (arm14 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 15, _ => intro hsite; exact (ldp_arm I hI hS4 H (words 15) (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hpure
        (fun s0 h => ⟨(hsite s0 h).1, (hsite s0 h).2.1, (hsite s0 h).2.2.2.2⟩))
  | 16, _ => intro hsite; exact (arm16 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 17, _ => intro hsite; exact (arm17 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 18, _ => intro hsite; exact (arm18 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 19, _ => intro hsite; exact (arm19 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 20, _ => intro hsite; exact (arm20 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 21, _ => intro hsite; exact (arm21 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 22, _ => intro hsite; exact (arm22 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 23, _ => intro hsite; exact (arm23 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 24, _ => intro hsite; exact (arm24 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 25, _ => intro hsite; exact (arm25 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 26, _ => intro hsite; exact (arm26 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 27, _ => intro hsite; exact (arm27 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 28, _ => intro hsite; exact (arm28 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 29, _ => intro hsite; exact (arm29 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 30, _ => intro hsite; exact (arm30 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 31, _ => intro hsite; exact (arm31 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 32, _ => intro hsite; exact (arm32 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 33, _ => intro hsite; exact (arm33 I hI inv a0 a1 a2 a3 b0 b1 b2 b3 _ hS4 H hsite)
  | 34, _ => intro hsite; exact (ret_arm I hI H (words 34) (by decide +kernel) ⟨30#5⟩ (by decide +kernel)
        hsite.1)
  | _ + 35, h => exact absurd h (by omega)

/-- **E1' adapter.** At body index `k` (`Ready k (seeReset p)`), under `RouteQuiet` at
`seeReset p`, a model cycle ending above EL0 is an IRQ/FIQ/SError entry keeping HCR_EL2. -/
theorem exit_interrupt (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (p t : State)
    (hR : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p))
    (hroute : RouteQuiet (seeReset p).regs)
    (hc : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL ≠ 0#2) :
    ∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
      Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, hsite, -, -, -, -, hw, hal, -⟩ := hR
  have hIn : IsaWitness.Std.Translate.InScope (seeReset p) (seeReset p).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  exact el_ne0_interrupt_hcr I hI H hcs hWR hRS (words k) hw sc
    (formOk_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 hS4 k hk (seeReset p) H hsite)
    (nonRaiser_words k hk) hroute hc hel

/-- **E1' adapter, `Inv` level** (the join's `hexit`, with `Route p := RouteQuiet (seeReset p).regs`;
`seeReset` changes only `SEE`). -/
theorem card_exit_hcr (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (p t : State)
    (hinv : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p)
    (hroute : RouteQuiet (seeReset p).regs)
    (hc : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL ≠ 0#2) :
    ∃ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls (seeReset p) t ∧
      Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs :=
  exit_interrupt I hI inv a0 a1 a2 a3 b0 b1 b2 b3 hS4 k hk p t hinv.2 hroute hc hel

/-- **Kit adapter, `Inv` level** (the join's `hkind`/`hlow`/`hNoSvc`/`hNoEmu`, and `hexit`): at body
index `k` under `RouteQuiet`, a model cycle ending above EL0 is a physical IRQ entry at vector
offset `0x80` (entry PC bits [8:7] = 1, so `entryKindOf = .irq`), not to EL3 when
`SCR_EL3.IRQ = 0`, and it keeps HCR_EL2. Depends on the model's FIQ-free GIC abstraction
(`CardExitHcr.el_ne0_irq`). -/
theorem card_exit_irq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) (k : Nat) (hk : k < 35) (p t : State)
    (hinv : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p)
    (hroute : RouteQuiet (seeReset p).regs)
    (hc : (__TopLevel (real := real) () : SailM Unit) (seeReset p) = .ok () t)
    (hel : t.regs.PSTATE.EL ≠ 0#2) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord), rec.exceptype = .Exception_IRQ ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧ t.regs.PSTATE.EL = el ∧
      IsaWitness.Std.Exception.Iesb.Receipt
        { IsaWitness.Std.Exception.Iesb.entrySub with
          spe := IsaWitness.Std.Exception.Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec (seeReset p).regs._PC 0x80 (seeReset p) t ∧
      (ArmFull.Functions._get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get (seeReset p).regs) = 0#1 → el ≠ 3#2) ∧
      t.regs._PC.extractLsb' 7 2 = 1#2 ∧
      Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, hsite, -, -, -, -, hw, hal, -⟩ := hinv.2
  have hIn : IsaWitness.Std.Translate.InScope (seeReset p) (seeReset p).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  have hok := formOk_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 hS4 k hk (seeReset p) H hsite
  obtain ⟨el, rec, hK, hel', hElT, hrec, hlow, hbits⟩ :=
    el_ne0_irq I hI H hcs hWR hRS (words k) hw sc hok (nonRaiser_words k hk) hroute hc hel
  obtain ⟨-, -, -, hhcr⟩ :=
    el_ne0_interrupt_hcr I hI H hcs hWR hRS (words k) hw sc hok (nonRaiser_words k hk) hroute hc hel
  exact ⟨el, rec, hK, hel', hElT, hrec, hlow, hbits, hhcr⟩

end CertiFFI.Generic.Card.LessThanBit.Exit
