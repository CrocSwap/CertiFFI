/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0SecKept
public import CertiFFI.Generic.Card.LessThanBit.EntryTrust
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.ModelIface.Step.Export.L6DebugRegisters

/-! # CT0EntryBridge (T6 condition (A)): CardEntryU ∧ CardEntryS ⇒ CardEntryC ∧ LtbScope 0

`card_mid_step` / `card_mid_start` with `SecKept` discharged by `CT0SecKept.secKept` (launch-1). -/

@[expose] public section
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Generic.Card.LessThanBit.CT0Step
namespace CertiFFI.Generic.Card.LessThanBit.CT0EntryBridge
open CertiFFI.Generic.Card.LessThanBit CT0Run CT0Scope CT0CenLocs
open CT0SecKept

section Mid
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
  [hSF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
set_option linter.unusedSectionVars false
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard

/-! ## Condition (A), piece 1: the card invariant and the register facts at a card entry -/

omit hCL hS4 hP hClean hDraws in
theorem pc_eq {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {base pa pb ret lb : BitVec 64} {img : Image}
    {s : State} (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hEL : s.regs.PSTATE.EL = 0#2) : s.regs._PC = base :=
  (IsaWitness.Release.Export.SvebAbiView.abiView_pc s hEL).symm.trans hU.pc

/-- **`CardInv 0` at a card entry** (`bodyXV_of_entry`: `Inv` at word 0 with `g0 := track gpr`,
`XView`; `x0`/`x1`/`x30` from `CardEntryU`). -/
theorem entry_cardInv (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : BitVec 64)
    (img : Image) (s : State)
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hS : CardEntryS base pa pb s) (hEL : s.regs.PSTATE.EL = 0#2) :
    CardInv I hI (real := real) base pa pb 0 s := by
  obtain ⟨⟨k, hk, hpc, hInv, hX⟩, -⟩ := bodyXV_of_entry I hI Words.invNoLs64 hCL hS4 hP hClean
    hDraws a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img s hU hS hEL
    (fun _ f hf => Words.invNoLs64_ls64 f hf) Words.invNoLs64_sub Words.invNoLs64_of_full
  have e : k = 0 := by
    have h0 : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by
      rw [pc_eq hU hEL]; simp
    exact CT0Run.idx_inj hk (by decide) (hpc.symm.trans h0)
  subst e
  have hx0 : (track s.regs.gpr).x0 = pa := hU.x0
  have hx1 : (track s.regs.gpr).x1 = pb := hU.x1
  have hx30 : (track s.regs.gpr).x30 = ret := hU.x30
  rw [hx0, hx1] at hX
  exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, track s.regs.gpr, hx0, hx1, by rw [hx30]; exact hU.retLine,
    by rw [hx30]; exact hU.retLow, hInv, hX⟩

omit hCL hS4 hP hClean hDraws in
theorem see_back (s : State) :
    Register.SEE.set (Register.SEE.get s.regs) (seeReset s).regs = s.regs := by
  rcases s with ⟨r, m, tg, e, o, x⟩
  simp only [seeReset, Register.SEE, Regs.ref_Int]
  have h : (r.bank_Int.set .SEE (-1)).set .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext y; by_cases hy : y = .SEE <;> simp [RegMap.set, hy]
  rw [h]

omit hCL hS4 hP hClean hDraws in
/-- Agreement back from the cycle start to the entry state (`seeReset` writes only `SEE`). -/
theorem agree_back [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] {ls : List Loc}
    (hls : ∀ l ∈ ls, (Loc.bInt .SEE).overlaps l = false) (s : State) :
    Agree ls (seeReset s).regs s.regs := by
  have h : Agree ls (seeReset s).regs
      (Register.SEE.set (Register.SEE.get s.regs) (seeReset s).regs) := fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
      (IsaWitness.Release.Export.CycleKeepsUser.seeSet_restore (Register.SEE.get s.regs)
        (seeReset s).regs) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact hls l hl) l (List.mem_singleton_self l)
  rwa [see_back] at h

omit hCL hS4 hP hClean hDraws in
/-- The register facts of `LtbScope 0` from the card invariant's `S3HypFullG` at `seeReset s`
(`seeReset` writes only `SEE`, which none of them reads). -/
theorem entry_regs (base pa pb : BitVec 64) (s : State)
    (hC : CardInv I hI (real := real) base pa pb 0 s)
    (hK0 : KernelMaintainedCfg (seeReset s).regs) :
    Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
      featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', -⟩ := hC
  obtain ⟨c0, acc, H, -⟩ := hI'.2
  obtain ⟨-, hnmi, htme, -⟩ := H.intCfg
  have hU : Debug.UserCtx s :=
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
      H.ready.aa64el0, H.ready.census.pmuCounters⟩
  have hNS : IsaWitness.Std.UserView.NonSecureCycle s.regs := H.nonSecure
  have hK : KernelMaintainedCfg s.regs :=
    IsaWitness.Release.Export.CycleKeepsUser.kmc_of_agree (agree_back (by decide +kernel) s) rfl
      hK0 hK0.mair
  have hOff : Debug.Off s := by
    obtain ⟨m, ⟨⟨wv, hw, hde, tda, st⟩, hecc, edecr⟩, spe, speIdle, brbe⟩ := H.ready.cfg.debugOff
    have ew := IsaWitness.Release.Export.CycleKeepsUser.answers_unique hw (IsaWitness.Std.Debug.edscr_answers (seeReset s))
    have eB : Exception.edscrB (seeReset s).regs = Exception.edscrB s.regs := rfl
    have e0 := IsaWitness.Release.Export.CycleKeepsUser.answers_unique hecc
      (IsaWitness.Std.Debug.edeccr_answers (seeReset s))
    have hecc' := IsaWitness.Std.Debug.edeccr_answers s
    have e1 : BitVec.slice (Register.OSECCR_EL1.get (seeReset s).regs) 0 32 =
      BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 := rfl
    rw [← e1, ← e0] at hecc'
    refine ⟨m, ⟨⟨Exception.edscrB s.regs, IsaWitness.Std.Debug.edscr_answers s, ?_, ?_, ?_⟩,
      hecc', edecr⟩,
      IsaWitness.ModelIface.Step.Export.L6DebugRegisters.speOff_of_regs hU hNS hK, speIdle,
      IsaWitness.ModelIface.Step.Export.L6DebugRegisters.brbeOff_of_regs hU hNS hK⟩
    · rw [← eB, ← ew]; exact hde
    · rw [← eB, ← ew]; exact tda
    · rw [← eB, ← ew]; exact st
  exact ⟨hOff, hU, hnmi, htme, H.hnoReset,
    H.ready.cfg.cycleReady.edesrZero⟩

end Mid

end CertiFFI.Generic.Card.LessThanBit.CT0EntryBridge
