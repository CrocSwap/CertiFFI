/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Index
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Witness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Rebuild
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Card

/-!
# `Card.LessThanBit.CT0Run`: the card runs 35 cycles from the CT0 witness states (O16)

`run_stK k`: from IsaWitness's CT0 witness state `LtbCt0Witness.stK k` (witness-only layout: code
at `0x80`, limbs at VA `8` and `0x48`), there is a run of exactly 35 user cycles
(`RunG (UserCycle real invNoLs64) 35`, entry to the card's `RET`) ending at the caller's `x30`
with `x0 = flow` of the two limbs. The caller's `x30` is `0` at `stK` (surge's launch layout), so
the `RET` lands at VA 0: fine for a model-level witness, not a realistic return. `ct0_runs`:
CT0's entry label relates `stK true` and `stK false` (`CT0Witness.slow_stK`), their registers
agree outside user content (CT0 rev 3's start-pair premise), both run 35 cycles, and the results
differ. With
`CT0Witness.ct0_nonvacuous` this is the run-existence half of CT0's non-vacuity (burn-3 20:55Z
REQUIRED item): `CT0LessThanBit`'s `RunG … 35 s t` premise is met by a related pair.

Route: `card_initV` (the line invariant `Inv 0 ∧ XView` from the entry facts:
`LtbCt0Entry`/`LtbCt0View`/`CT0Entry.xview_stK`), `card_stepSafeW` and `bodyAll` (each body step
to the next word; the RET step to `x30` with `Final`), `Progress.progress` (some step exists from
each line state under `QuietPend`; surge's D2f) and `SvebM1b.line_entryToReturn_exact` (exactly
`n` steps). At `inv = Words.invNoLs64` the inventory facts are discharged (`invNoLs64_*`,
`Hav.hav_all`), as in `card_v1T`.

Open inputs: `run_stK`/`ct0_runs` carry the card's section premises (`hCL hS4 hP hClean hDraws`);
`ct0_runs_discharged` instantiates them by their theorems (C2, S4, CallNoSee, CanonDraws; the S4
fact classes as registered instances). `QuietPend` is kept at every line state: `HCR_EL2` by the
rebuild frame (`next_agree`, `host_of_rebuildAgree`), `__GIC_Pending` by `hGIC` (a model cycle
leaves it unchanged or `none`), which `ct0_runs_discharged` instantiates by launch-1's
`GicPendingMono.instrCycle_gicPendingMono`: the model's timer/PMU/SPE interrupt raising lives in
`__CycleEnd`, which `InstrCycle` does not run (no async interrupt is generated in-cycle). Run
existence rests `StepProgG` (`Progress.progress`).
-/

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK secK)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Entry (limbA limbB)

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
set_option linter.unusedSectionVars false
set_option autoImplicit false

open CertiFFI.Programs.Signer.Function.Card.LessThanBit

private theorem x30_notLine : ∀ j, j < 35 → regsK.gpr[30] ≠ 0x80#64 + BitVec.ofNat 64 (4 * j) := by
  decide +kernel

/-- The return address at `stK k` is off the card's line. -/
theorem x30_out (k : Bool) : ¬ InLine 0x80#64 35 (track (stK k).regs.gpr).x30 :=
  fun ⟨j, hj, e⟩ => x30_notLine j hj e

/-- The return address at `stK k` is a user VA. -/
theorem x30_low (k : Bool) : (track (stK k).regs.gpr).x30.toNat < 2 ^ 55 := by
  show regsK.gpr[30].toNat < 2 ^ 55
  decide +kernel

private theorem btn : Register.BTypeNext.get regsK = 0#2 := by decide +kernel
private theorem noEret : ∀ k : Nat, k < 34 → (words k).extractLsb' 12 20 ≠ eretTop := by decide
private theorem cw0 : codeWord (cb 0 0) (cb 0 1) (cb 0 2) (cb 0 3) = words 0 := by decide +kernel

/-- `RunG` extended by one step at the end. -/
theorem runG_snoc {step : State → State → Prop} {m : Nat} {s u t : State}
    (r : RunG step m s u) (h : step u t) : RunG step (m + 1) s t := by
  induction r with
  | zero => exact .succ h (.zero _)
  | succ h1 _ ih => exact .succ h1 (ih h)

/-- `SvebM1b.line_entryToReturn_exact` with the oracle kept only at line states (burn-3 21:04Z:
a `∀`-over-all-cycles `OracleKeptG` may be refutable; existence needs only the line's own steps). -/
theorem line_fromR (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) :
    ∀ (j k : Nat) (s : State), k + j = n - 1 → k < n →
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      ∃ t, RunG step (j + 1) s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro j
  induction j with
  | zero =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    have hq' := hkeep k s u hk hpc hI hu hq
    have hk1 : k = n - 1 := by omega
    subst hk1
    obtain ⟨hret, hf⟩ := hlast s u hpc hI hu
    exact ⟨u, RunG.succ hu (RunG.zero u), hret, hf, hq'⟩
  | succ j ih =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI hu
    obtain ⟨t, hrt, hret, hf, hqt⟩ :=
      ih (k + 1) u (by omega) (by omega) hpu hIu (hkeep k s u hk hpc hI hu hq)
    exact ⟨t, RunG.succ hu hrt, hret, hf, hqt⟩

section Run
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
  {real : Type} [SailReal real] [SailReal.Laws real]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **The card invariant at the CT0 witness entry**: `Inv 0 ∧ XView` at `stK k` with the
register file `track (stK k).regs.gpr` (`card_initV`; CT0 rev 6's `CardEntryC`). -/
theorem inv0_stK (k : Bool) :
    Inv I hI (real := real) Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0
        (track (stK k).regs.gpr) 0 (stK k) ∧
      XView 0x80#64 (track (stK k).regs.gpr).x0 (track (stK k).regs.gpr).x1
        (limbA k) 0 0 0 (limbB k) 0 0 0 (stK k) := by
  have hout := x30_out k
  have hx := x30_low k
  generalize hg : track (stK k).regs.gpr = g0 at hout hx
  have hav : ∀ j : Nat, j + 1 < 35 → FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs) (words j) :=
    fun j hj => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all j hj)
  have hS := card_stepSafeW I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    (limbA k) 0 0 0 (limbB k) 0 0 0 0x80#64 g0 hout hx hav
    (fun j hj => noEret j (by omega)) Words.invNoLs64_of_full
  have hpc : (stK k).regs._PC = 0x80#64 := CT0WF.pc
  have hss := CT0WF.seeReset_stK k
  have hX : XView 0x80#64 (track (stK k).regs.gpr).x0 (track (stK k).regs.gpr).x1
      (limbA k) 0 0 0 (limbB k) 0 0 0 (stK k) := by
    rw [show (track (stK k).regs.gpr).x0 = 0#64 from CT0WF.x0,
      show (track (stK k).regs.gpr).x1 = 0x40#64 from CT0WF.x1]
    exact CT0Entry.xview_stK k
  have hc0 := CT0Entry.codeImage_stK k 0 (by decide)
  rw [show (0x80#64 : BitVec 64) + BitVec.ofNat 64 (4 * 0) = 0x80#64 from rfl] at hc0
  have hL := card_initV I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    (limbA k) 0 0 0 (limbB k) 0 0 0 0x80#64 (stK k) hpc
    (by rw [hss]; exact CT0WF.chip k)
    (by rw [hss]; exact CT0WF.maintained k)
    (by rw [hss]; exact CT0WF.entryRun k)
    (by rw [hss]; exact CT0WF.cfgScope k)
    (by rw [hss]; exact CT0WF.emu k)
    (by rw [hss]; exact CT0WF.userP k)
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
    (by rw [hss]; exact CT0WF.cfg0_stK k)
    (by rw [hss, hpc]; decide)
    (by rw [hss, hpc]; exact ⟨cb 0 0, cb 0 1, cb 0 2, cb 0 3, cw0, hc0⟩)
    (by rw [hss]; exact CT0WF.profInv.1)
    (by rw [hss]; exact btn) hX
  rw [hg] at hL
  have h0 : Inv I hI (real := real) Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0 g0 0 (stK k) ∧
      XView 0x80#64 g0.x0 g0.x1 (limbA k) 0 0 0 (limbB k) 0 0 0 (stK k) := by
    rcases hL with ⟨j, hj, hpcj, hI0⟩ | ⟨hr, -⟩
    · rw [hpc, show (0x80#64 : BitVec 64) = 0x80#64 + BitVec.ofNat 64 (4 * 0) from rfl] at hpcj
      have e := idx_inj (by decide) hj hpcj
      subst e
      exact hI0
    · exact absurd ⟨0, by decide, by rw [← hr, hpc]; rfl⟩ hout
  exact h0

/-- **The card runs exactly 35 cycles from `stK k`**, to the caller's `x30`, with `x0 = flow` of
the limbs `a = (limbA k, 0, 0, 0)`, `b = (limbB k, 0, 0, 0)`. -/
private theorem run_stK (k : Bool)
    (hGIC : ∀ s t, InstrCycle real Words.invNoLs64 s t →
      ArmFull.Register.__GIC_Pending.get t.regs = none ∨
        ArmFull.Register.__GIC_Pending.get t.regs = ArmFull.Register.__GIC_Pending.get s.regs) :
    ∃ t, RunG (UserCycle real Words.invNoLs64) 35 (stK k) t ∧
      t.regs._PC = (stK k).regs.gpr[30] ∧
      t.regs.gpr[0] = flow (limbA k) 0 0 0 (limbB k) 0 0 0 := by
  have hout := x30_out k
  have hx := x30_low k
  generalize hg : track (stK k).regs.gpr = g0 at hout hx
  have hav : ∀ j : Nat, j + 1 < 35 → FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs) (words j) :=
    fun j hj => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all j hj)
  have hS := card_stepSafeW I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    (limbA k) 0 0 0 (limbB k) 0 0 0 0x80#64 g0 hout hx hav
    (fun j hj => noEret j (by omega)) Words.invNoLs64_of_full
  have hpc : (stK k).regs._PC = 0x80#64 := CT0WF.pc
  have hss := CT0WF.seeReset_stK k
  have hX : XView 0x80#64 (track (stK k).regs.gpr).x0 (track (stK k).regs.gpr).x1
      (limbA k) 0 0 0 (limbB k) 0 0 0 (stK k) := by
    rw [show (track (stK k).regs.gpr).x0 = 0#64 from CT0WF.x0,
      show (track (stK k).regs.gpr).x1 = 0x40#64 from CT0WF.x1]
    exact CT0Entry.xview_stK k
  have hc0 := CT0Entry.codeImage_stK k 0 (by decide)
  rw [show (0x80#64 : BitVec 64) + BitVec.ofNat 64 (4 * 0) = 0x80#64 from rfl] at hc0
  have hL := card_initV I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    (limbA k) 0 0 0 (limbB k) 0 0 0 0x80#64 (stK k) hpc
    (by rw [hss]; exact CT0WF.chip k)
    (by rw [hss]; exact CT0WF.maintained k)
    (by rw [hss]; exact CT0WF.entryRun k)
    (by rw [hss]; exact CT0WF.cfgScope k)
    (by rw [hss]; exact CT0WF.emu k)
    (by rw [hss]; exact CT0WF.userP k)
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
    (by rw [hss]; exact CT0WF.cfg0_stK k)
    (by rw [hss, hpc]; decide)
    (by rw [hss, hpc]; exact ⟨cb 0 0, cb 0 1, cb 0 2, cb 0 3, cw0, hc0⟩)
    (by rw [hss]; exact CT0WF.profInv.1)
    (by rw [hss]; exact btn) hX
  rw [hg] at hL
  have hav35 : ∀ j : Nat, j < 35 →
      FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words j) := by
    intro j hj
    by_cases h34 : j + 1 < 35
    · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav j h34)
    · have e : j = 34 := by omega
      subst e
      exact Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret
  have hkeepL : ∀ j u t, j < 35 → u.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * j) →
      (Inv I hI (real := real) Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0 g0 j u ∧
        XView 0x80#64 g0.x0 g0.x1 (limbA k) 0 0 0 (limbB k) 0 0 0 u) →
      UserCycle real Words.invNoLs64 u t → QuietPend u.regs → QuietPend t.regs := by
    intro j u t hj _ hIu hc hq
    obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0
      j u hIu.1.2
    have hag := next_agree B (hav35 j hj) hc
    obtain ⟨c0, acc0, H, -⟩ := hIu.1.2
    have hc0 : ∃ c1, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c1 := by
      rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
    obtain ⟨c1, hc1⟩ := hc0
    obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hag
    have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hhcr
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨?_, by rw [hh]; exact hq2⟩
    rcases hGIC _ _ hc with h | h
    · exact h
    · rw [h]; exact hq1
  have h0 : Inv I hI (real := real) Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0 g0 0 (stK k) ∧
      XView 0x80#64 g0.x0 g0.x1 (limbA k) 0 0 0 (limbB k) 0 0 0 (stK k) := by
    rcases hL with ⟨j, hj, hpcj, hI0⟩ | ⟨hr, -⟩
    · rw [hpc, show (0x80#64 : BitVec 64) = 0x80#64 + BitVec.ofNat 64 (4 * 0) from rfl] at hpcj
      have e := idx_inj (by decide) hj hpcj
      subst e
      exact hI0
    · exact absurd ⟨0, by decide, by rw [← hr, hpc]; rfl⟩ hout
  obtain ⟨t, hrun, -, hfin, -⟩ := line_fromR (UserCycle real Words.invNoLs64)
    0x80#64 g0.x30 35
    (fun j s => Inv I hI (real := real) Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0 g0 j s ∧
      XView 0x80#64 g0.x0 g0.x1 (limbA k) 0 0 0 (limbB k) 0 0 0 s)
    (Final (limbA k) 0 0 0 (limbB k) 0 0 0 g0) (fun s => QuietPend s.regs)
    (fun j s t hj hps hIs hc => by
      obtain ⟨hp, -⟩ := bodyAll I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
        (limbA k) 0 0 0 (limbB k) 0 0 0 g0 j hj s t hIs.1 hc
      have hpt : t.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [hp]; exact pc_next _ _ j hps
      obtain ⟨hLt, -⟩ := hS _ s t ⟨j, by omega, rfl⟩ hps (Or.inl ⟨j, by omega, rfl, hIs⟩) hc
      refine ⟨hpt, ?_⟩
      rcases hLt with ⟨j', hj', hpj', hI'⟩ | ⟨hr, -⟩
      · rw [hpt] at hpj'
        have e := idx_inj hj hj' hpj'
        subst e
        exact hI'
      · exact absurd ⟨j + 1, hj, by rw [← hr, hpt]⟩ hout)
    (fun s t hps hIs hc => by
      obtain ⟨hLt, hr⟩ := hS _ s t ⟨34, by decide, rfl⟩ hps (Or.inl ⟨34, by decide, rfl, hIs⟩) hc
      rcases hr with hret | ⟨⟨j', hj', hpj'⟩, hrank⟩
      · rcases hLt with ⟨j', hj', hpj', -⟩ | ⟨-, hf⟩
        · exact absurd ⟨j', hj', by rw [← hret]; exact hpj'⟩ hout
        · exact ⟨hret, hf⟩
      · exfalso
        unfold lineRank at hrank
        rw [hpj', idx_of (n := 35) (by decide) hj',
          idx_of (n := 35) (by decide) (by decide : 34 < 35)] at hrank
        omega)
    (fun pc s hin hps hR hq =>
      Progress.progress I hI Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0 g0 0x80#64 g0.x30
        (Final (limbA k) 0 0 0 (limbB k) 0 0 0 g0) hS4 hout pc s hin hps
        (hR.imp (fun ⟨j, hj, e, h⟩ => ⟨j, hj, e, h.1⟩) id) hq)
    hkeepL (35 - 1) 0 (stK k) (by omega) (by decide) (by rw [hpc]; rfl) h0
    CT0WF.quiet
  subst hg
  exact ⟨t, hrun, hfin⟩

/-- **CT0's run existence at a related pair**: `stK true` and `stK false` are related at the
card's entry label, have equal registers outside user content (CT0 rev 3's start-pair premise;
here the registers are equal), both run the card's 35 cycles, and the results differ (`1 < 0`
vs `0 < 1`). -/
theorem ct0_runs
    (hGIC : ∀ s t, InstrCycle real Words.invNoLs64 s t →
      ArmFull.Register.__GIC_Pending.get t.regs = none ∨
        ArmFull.Register.__GIC_Pending.get t.regs = ArmFull.Register.__GIC_Pending.get s.regs) :
    SLow (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0) (stK true) (stK false) ∧
      IsaWitness.Std.Leak.UserContentRegsEq (stK true).regs (stK false).regs ∧
      (∃ t, RunG (UserCycle real Words.invNoLs64) 35 (stK true) t ∧
        t.regs.gpr[0] = flow 1 0 0 0 0 0 0 0) ∧
      (∃ t', RunG (UserCycle real Words.invNoLs64) 35 (stK false) t' ∧
        t'.regs.gpr[0] = flow 0 0 0 0 1 0 0 0) ∧
      flow 1 0 0 0 0 0 0 0 ≠ flow 0 0 0 0 1 0 0 0 := by
  obtain ⟨t, h, -, ht⟩ := run_stK I hI hCL hS4 hP hClean hDraws true hGIC
  obtain ⟨t', h', -, ht'⟩ := run_stK I hI hCL hS4 hP hClean hDraws false hGIC
  exact ⟨slow_stK, CT0WF.userContentRegsEq_stK true false,
    ⟨t, h, ht⟩, ⟨t', h', ht'⟩, flow_differs⟩

end Run

/-! ## The code words' fetch PAs at the witness (CT0 rev 6.3 `CodePAs`) -/

private def chkF (cc : Translate.Cfg) (i : Nat) : Bool :=
  match Translate.okResult (Translate.translate cc CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC
      ⟨true, false, false, true⟩ (BitVec.ofNat 64 i)) with
  | some (pa, _) => pa == 0x20000 + i
  | none => true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chkFAll : (List.range 35).all (fun j =>
    match Translate.cfgAt CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.stC 0#64 with
    | some cc => chkF cc (0x80 + 4 * j)
    | none => true) = true := by decide +kernel

private theorem word_pa (k : Bool) (j : Nat) (hj : j < 35)
    (c : Translate.Cfg) (hc : Translate.cfgAt (stK k) (0x80#64 + BitVec.ofNat 64 (4 * j)) = some c)
    (pa : Nat) (u : Option Translate.LeafUpdate)
    (hr : Translate.okResult (Translate.translate c (Translate.memOf (stK k))
      ⟨true, false, false, true⟩ (0x80#64 + BitVec.ofNat 64 (4 * j))) = some (pa, u)) :
    pa = 0x20000 + (0x80 + 4 * j) := by
  have e : (0x80#64 : BitVec 64) + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (0x80 + 4 * j) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e] at hc hr
  rw [CT0WF.cfgAt_stK] at hc
  rw [CT0WF.translate_stK k _ c hc,
    CT0WF.ltbMem] at hr
  have hk := List.all_eq_true.mp chkFAll j (List.mem_range.mpr hj)
  rw [← CT0WF.cfgAt_low (0x80 + 4 * j) (by omega), hc] at hk
  simp only [chkF, hr, beq_iff_eq] at hk
  exact hk

/-- All 35 fetches succeed. CodePAs excludes each of the 140 physical
bytes, even when only one byte of a word is marked secret. -/
theorem codePAs_iff (k : Bool) (sec : Nat → Prop) :
    CodePAs 0x80#64 sec (stK k) ↔ ∀ n < 140, ¬ sec (0x20080 + n) := by
  constructor
  · intro publicCode n hn
    let j := n / 4
    have hj : j < 35 := by unfold j; omega
    have ok := (CT0WF.codeByte_stK k (0x80 + 4 * j) (by omega) (by omega)).2
    have e : (0x80#64 : BitVec 64) + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (0x80 + 4 * j) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [← e] at ok
    unfold Translate.el0FetchPA? at ok
    cases hc : Translate.cfgAt (stK k) (0x80#64 + BitVec.ofNat 64 (4 * j)) with
    | none => simp [hc] at ok
    | some c =>
      cases hr : Translate.okResult (Translate.translate c (Translate.memOf (stK k))
          ⟨true, false, false, true⟩ (0x80#64 + BitVec.ofNat 64 (4 * j))) with
      | none => simp [hc, hr] at ok
      | some pair =>
        obtain ⟨pa, u⟩ := pair
        have hp := word_pa k j hj c hc pa u hr
        have h := publicCode j hj c hc pa u hr (n % 4) (by omega)
        change ¬ sec (pa + n % 4) at h
        rw [show pa + n % 4 = 0x20080 + n by unfold j at hp; omega] at h
        exact h
  · intro disjoint j hj c hc pa u hr i hi
    have hp := word_pa k j hj c hc pa u hr
    change ¬ sec (pa + i)
    rw [show pa + i = 0x20080 + (4 * j + i) by omega]
    exact disjoint _ (by omega)

/-- Every code word's fetch PA at `stK k` is `0x20000 + VA`, outside `secK`. -/
theorem codePAs_stK (k : Bool) : CodePAs 0x80#64 secK (stK k) := by
  apply (codePAs_iff k secK).mpr
  intro n hn
  unfold secK
  omega

/-- `LdpEnv` at the witness: EL2&0, no NV2, the last decode A64 (CT0 rev 6.4). -/
theorem ldpEnv_stK (k : Bool) : LdpEnv (stK k) := by
  have hr : (match Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0)
      (stK k) with
      | some .Regime_EL20 => true | _ => false) = true := by cases k <;> decide +kernel
  have hm : (match (stK k).regs.«__ThisInstrEnc» with
      | .__T16 => false | _ => true) = true := by cases k <;> decide +kernel
  refine ⟨?_, by cases k <;> decide +kernel, fun h => by rw [h] at hm; cases hm⟩
  split at hr
  · rename_i h1; exact h1
  · cases hr

section Discharged
open IsaWitness.ModelIface.Arch.ArchFacts
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [Translate.Internal.Facts.Facts]
  [Translate.Internal.PropsWalk.Facts]
  [Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [Translate.Internal.L2.TopAddr.Facts]
  [Translate.Internal.L2.TopFull.Facts]
  [Translate.Internal.L2.TopFrame.Facts]
  [Translate.Internal.WpDet.Facts]
  [Translate.Internal.L2.Loop.Facts]
  [Translate.Internal.L2.Pre.Facts]
  [Translate.Internal.L2.AFDB.Facts]
  [Translate.Internal.L2.Igp.Facts]
  [Translate.Internal.L2.S1Top.Facts]
  [Translate.Internal.L2.Tail.Facts]
  [Fetch.FetchTransport.Facts]
  [Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [Exception.Internal.RestoreAlg.Facts]
  [Exception.Internal.RestoreCompose.Facts]
  [Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]

include I hI

/-- **CT0's run existence, model facts discharged** (burn-3 21:04Z): `ct0_runs` with the card's
section premises instantiated by their theorems: `hCL` by `Export.C2.cfgAtControlLocal`, `hS4`
by `Export.S4.s4_fetchInstr` (the S4 fact classes, registered instances), `hP` by
`CallNoSee.primNoSee_call modelCallsNoSee`, `hClean`/`hDraws` by `CanonDraws`, and `hGIC` by
`GicPendingMono.instrCycle_gicPendingMono`. No open input. -/
theorem ct0_runs_discharged :
    SLow (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0) (stK true) (stK false) ∧
      IsaWitness.Std.Leak.UserContentRegsEq (stK true).regs (stK false).regs ∧
      (∃ t, RunG (UserCycle real Words.invNoLs64) 35 (stK true) t ∧
        t.regs.gpr[0] = flow 1 0 0 0 0 0 0 0) ∧
      (∃ t', RunG (UserCycle real Words.invNoLs64) 35 (stK false) t' ∧
        t'.regs.gpr[0] = flow 0 0 0 0 1 0 0 0) ∧
      flow 1 0 0 0 0 0 0 0 ≠ flow 0 0 0 0 1 0 0 0 :=
  ct0_runs I hI CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr
    CT0WF.primNoSee
    (CT0WF.canon_seeClean I hI)
    (CT0WF.canon_drawsSafe I hI real)
    (fun _ _ h => CT0WF.instrCycle_gicPendingMono h)

/-- **CT0 rev 6 non-vacuity** (review-ct, Doug D2049): the CT0 witness pair is related by the
entry label, both states satisfy rev 6's `CardEntryC` (the l6 card invariant at word 0, with
`x0 = 0`, `x1 = 0x40`, the return address off the line and below `2^55`), their registers
agree outside user content, and both run 35 user cycles.
Model facts discharged as in `ct0_runs_discharged`.

Witness note (reviewer-2 LOW-1): this is model-level non-vacuity only. Both limb objects sit on
the CODE page (`x0 = 0`, `x1 = 0x40`: limbs at PA `0x20008` and `0x20048`), a layout that
D-CT0LAYOUT's deployment classes (heap arena / image R segment, never a code page) exclude. It
does not exercise the deployment layout. -/
theorem ct0C_nonvacuous :
    SLow (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0) (stK true) (stK false) ∧
      CardEntryC I hI (real := real) 0x80#64 0#64 0x40#64 secK (stK true) ∧
      CardEntryC I hI (real := real) 0x80#64 0#64 0x40#64 secK (stK false) ∧
      IsaWitness.Std.Leak.UserContentRegsEq (stK true).regs (stK false).regs ∧
      (∃ t, RunG (UserCycle real Words.invNoLs64) 35 (stK true) t) ∧
      (∃ t', RunG (UserCycle real Words.invNoLs64) 35 (stK false) t') := by
  have hE : ∀ k : Bool, CardEntryC I hI (real := real) 0x80#64 0#64 0x40#64 secK (stK k) :=
    fun k => by
    have h := inv0_stK I hI CT0WF.cfgAtControlLocal
      CT0WF.s4_fetchInstr
      CT0WF.primNoSee
      (CT0WF.canon_seeClean I hI)
      (CT0WF.canon_drawsSafe I hI real) k
    have e0 : (track (stK k).regs.gpr).x0 = 0#64 := CT0WF.x0
    have e1 : (track (stK k).regs.gpr).x1 = 0x40#64 := CT0WF.x1
    rw [e0, e1] at h
    exact ⟨⟨_, _, _, _, _, _, _, _, _, e0, e1, x30_out k, x30_low k, h.1, h.2⟩, codePAs_stK k,
      ldpEnv_stK k, by decide, by decide⟩
  obtain ⟨hs, hu, ⟨t, ht, -⟩, ⟨t', ht', -⟩, -⟩ := ct0_runs_discharged I hI (real := real)
  exact ⟨hs, hE true, hE false, hu, ⟨t, ht⟩, ⟨t', ht'⟩⟩

include I hI real in
/-- **D2190 at the witness** (reviewer-2, D2049): word 0's start label holds at the real
`seeReset` pair; its public set `ltbPub 0` contains each `profPubLocs` register (`MDCR_EL3`,
`PMBLIMITR_EL1`, `PMBSR_EL1`, `PMSCR_EL1`, `PMSCR_EL2`, `PMSIDR_EL1`), and the pair agrees on
them (the two states share the register file `regsK`). -/
theorem ct0C_profPub_seeReset :
    SLow (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0)
        (seeReset (stK true)) (seeReset (stK false)) ∧
      (∀ l ∈ profPubLocs, l ∈ ltbPub 0) ∧
      Agree profPubLocs (seeReset (stK true)).regs (seeReset (stK false)).regs := by
  rw [CT0WF.seeReset_stK, CT0WF.seeReset_stK]
  refine ⟨(ct0_runs_discharged I hI (real := real)).1, ?_, ?_⟩
  · have hng : ∀ l ∈ profPubLocs, ∀ i, l ≠ Loc.gpr i := by decide
    intro l hl
    exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ hl),
      ltbKeep_of_ne (hng l hl)⟩
  · exact IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _

end Discharged

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
