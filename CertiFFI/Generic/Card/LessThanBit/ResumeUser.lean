/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBitJoin
public import OSWitness.Standard.V1ResumeEl0

/-!
# `Generic.Card.LessThanBit.ResumeUser`: the user half of `hRes` (P1, tworun)

At a resume of the card thread after a kernel entry from a body state `p` (`BodyXV`):
* the resume target `s'` is at EL0 (the contract resume law, `ResumeBase`);
* its PC, general-purpose registers and `PSTATE.BTYPE` are `p`s (BTYPE: the saved SPSR's
  bits 11:10 are `p`s BTYPE or zero, `psr_btype`/`entrySpsr_btype`; `p`s is zero, `StartX`):
  `ViewKept` keeps the user registers from the
  entry state `t`, and the interrupt receipt of the entry (`Exit.card_exit_irq`) saves
  `ELR = p.PC` and keeps every GPR (`entryKept_of_receipt`);
* `XView` holds at `s'`: the views at `t` are `p`s (`view_of_interrupt`), the code and data image is
  carried by `ViewKept` (`x_of_viewKept`, residency at `s'` from the antecedent), and the walk and
  leaf facts at `s'` come from `CardEntryS s'`.
-/
@[expose] public section
set_option autoImplicit false

open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.V1Join
namespace CertiFFI.Generic.Card.LessThanBit

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception
private theorem factor_ok_ite {ε σ α : Type} (c : Prop) [Decidable c] (a b : α) (s : σ) :
    (if c then (EStateM.Result.ok a s : EStateM.Result ε σ α) else .ok b s) =
      .ok (if c then a else b) s := by
  split <;> rfl

private def btField (x : BitVec 64) := x.extractLsb' 10 2

private theorem btField_update (x : BitVec 64) (i n : Nat) (y : BitVec n)
    (h : i + n ≤ 10 ∨ 12 ≤ i) :
    btField (Sail.BitVec.updateSubrange' x i n y) = btField x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : 10 + j < 64 := by omega
  simp only [btField, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : 10 + j < i
  · simp [he]
  · have ho : ¬10 + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ 10 + j - i)]

private theorem btField_cond (x : BitVec 64) (i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (h : i + n ≤ 10 ∨ 12 ≤ i) :
    btField (if p then Sail.BitVec.updateSubrange' x i n y else x) = btField x := by
  split
  · exact btField_update x i n y h
  · rfl

private theorem btField_set (x : BitVec 64) (y : BitVec 2) :
    btField (Sail.BitVec.updateSubrange' x 10 2 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬10 + j < 10 := by omega
  have small : 10 + j < 64 := by omega
  simp only [btField, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

private theorem btField_zeros : btField (Zeros (n := 64)) = 0#2 := by decide

/-- The PSR an AArch64 exception entry saves carries `PSTATE.BTYPE` in bits 11:10 when FEAT_BTI is
implemented, and zero there otherwise. -/
theorem psr_btype [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 10 2 =
      (if featureAt s.regs .FEAT_BTI then s.regs.PSTATE.BTYPE else 0#2) := by
  have hMode : UsingAArch32 () s = .ok false s :=
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, IsaWitness.Std.sail_ite_apply, factor_ok_ite, ArmFull.assert,
    PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  show btField _ = _
  rcases hb : featureAt s.regs .FEAT_BTI <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first
    | rw [btField_set]
    | (rw [btField_cond]; case h => decide)
    | (rw [btField_update]; case h => decide)
  all_goals exact btField_zeros

/-- An entry's saved SPSR has BTYPE zero when the PSR it saved does. -/
theorem entrySpsr_btype (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws)
    (h : q.psr.extractLsb' 10 2 = 0#2) : (entrySpsr q rec d).extractLsb' 10 2 = 0#2 := by
  show btField _ = _
  simp only [entrySpsr, Sail.BitVec.updateSubrange]
  split
  · rw [btField_set]
  · split
    · rw [btField_update _ _ _ _ (by decide)]; exact h
    · exact h

private def bitF (k : Nat) (x : BitVec 64) := x.extractLsb' k 1

private theorem bitF_update (x : BitVec 64) (k i n : Nat) (y : BitVec n) (hk : k < 64)
    (h : i + n ≤ k ∨ k + 1 ≤ i) :
    bitF k (Sail.BitVec.updateSubrange' x i n y) = bitF k x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : k + j < 64 := by omega
  simp only [bitF, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : k + j < i
  · simp [he]
  · have ho : ¬k + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ k + j - i)]

private theorem bitF_cond (x : BitVec 64) (k i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (hk : k < 64) (h : i + n ≤ k ∨ k + 1 ≤ i) :
    bitF k (if p then Sail.BitVec.updateSubrange' x i n y else x) = bitF k x := by
  split
  · exact bitF_update x k i n y hk h
  · rfl

private theorem bitF_set (x : BitVec 64) (k : Nat) (y : BitVec 1) (hk : k < 64) :
    bitF k (Sail.BitVec.updateSubrange' x k 1 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬k + j < k := by omega
  have small : k + j < 64 := by omega
  simp only [bitF, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

private theorem bit1_access (b : BitVec 1) : BitVec.access b 0 = b := by
  revert b; decide

private theorem bitF_zeros24 : bitF 24 (Zeros (n := 64)) = 0#1 := by decide
private theorem bitF_zeros12 : bitF 12 (Zeros (n := 64)) = 0#1 := by decide

/-- (F4, Doug's CardFrame yes 21:05Z) The PSR an AArch64 exception entry saves carries
`PSTATE.DIT` in bit 24 when FEAT_DIT is implemented, and zero there otherwise. -/
theorem psr_dit [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 24 1 =
      (if featureAt s.regs .FEAT_DIT then s.regs.PSTATE.DIT else 0#1) := by
  have hMode : UsingAArch32 () s = .ok false s :=
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, IsaWitness.Std.sail_ite_apply, factor_ok_ite, ArmFull.assert,
    PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  show bitF 24 _ = _
  rcases hb : featureAt s.regs .FEAT_DIT <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first
    | (rw [bitF_set] <;> try decide)
    | (rw [bitF_cond] <;> try decide)
    | (rw [bitF_update] <;> try decide)
  all_goals first | exact bitF_zeros24 | rfl | (simp only [Bit]; exact bit1_access _)

/-- (F4) The PSR an AArch64 exception entry saves carries `PSTATE.SSBS` in bit 12 when FEAT_SSBS
is implemented, and zero there otherwise. -/
theorem psr_ssbs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    psr.extractLsb' 12 1 =
      (if featureAt s.regs .FEAT_SSBS then s.regs.PSTATE.SSBS else 0#1) := by
  have hMode : UsingAArch32 () s = .ok false s :=
    IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run s hRW h64
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    hMode, hRW, HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI,
    HaveSSBSExt, HaveBTIExt, IsaWitness.Std.sail_ite_apply, factor_ok_ite, ArmFull.assert,
    PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  show bitF 12 _ = _
  rcases hb : featureAt s.regs .FEAT_SSBS <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first
    | (rw [bitF_set] <;> try decide)
    | (rw [bitF_cond] <;> try decide)
    | (rw [bitF_update] <;> try decide)
  all_goals first | exact bitF_zeros12 | rfl | (simp only [Bit]; exact bit1_access _)

/-- (F4) An entry's saved SPSR keeps the saved PSR's bit `k` for `k ∉ {2, 3, 10, 11}` (the
`nvAdj` and BTYPE updates); used at `k = 24` (DIT) and `k = 12` (SSBS). -/
theorem entrySpsr_bit (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws) (k : Nat)
    (hk : k < 64) (h3 : k < 2 ∨ 4 ≤ k) (h10 : k < 10 ∨ 12 ≤ k) :
    (entrySpsr q rec d).extractLsb' k 1 = q.psr.extractLsb' k 1 := by
  show bitF k _ = bitF k _
  simp only [entrySpsr, Sail.BitVec.updateSubrange]
  split
  · rw [bitF_update _ _ _ _ _ hk (by omega)]
    split
    · rw [bitF_update _ _ _ _ _ hk (by omega)]
    · rfl
  · split
    · rw [bitF_update _ _ _ _ _ hk (by omega)]
    · rfl

open OSWitness.Linux (linuxOS)
open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?)

/-- The SEE reset keeps the EL0 read and fetch views. -/
theorem views_seeReset [IsaWitness.ModelIface.Step.StepFacts] (p : State) (x : BitVec 64) :
    el0ReadByte? (seeReset p) x = el0ReadByte? p x ∧
      el0FetchPA? (seeReset p) x = el0FetchPA? p x := by
  have hm : Translate.memOf (seeReset p) = Translate.memOf p := rfl
  refine ⟨?_, ?_⟩
  · simp only [el0ReadByte?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset p x, hm]
    rfl
  · simp only [el0FetchPA?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset p x, hm]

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


variable (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)

include hS4 in
/-- **P1, `hRes` user half.** -/
theorem hRes_user {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {tidOf : Nat → Nat}
    {main : Nat} {F : VA → Prop} (base : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : OSWitness.Linux.LinuxK)
    (p t s' : State) (k' : OSWitness.Linux.LinuxK)
    (hB : BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
      base g0 p)
    (hE : EntryStep real p t)
    (hev : (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k'))
    (hv : ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s'))
    (hFc : ∀ va, InFc base g0.x0 g0.x1 va → F va)
    (hS : s'.regs.PSTATE.EL = 0#2 →
      CardEntryS base g0.x0 g0.x1 s' ∧ ResidentX base g0.x0 g0.x1 s') :
    s'.regs.PSTATE.EL = 0#2 ∧ s'.regs._PC = p.regs._PC ∧ s'.regs.gpr = p.regs.gpr ∧
      s'.regs.PSTATE.BTYPE = p.regs.PSTATE.BTYPE ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s' := by
  have hel' : s'.regs.PSTATE.EL = 0#2 :=
    OSWitness.Standard.V1ResumeEl0.linuxOS_resume_el0 hev
  obtain ⟨hCE, hRX⟩ := hS hel'
  obtain ⟨⟨kk, hkk, hpc, hInv, hX⟩, hHost⟩ := hB
  obtain ⟨hc, hel0, hel⟩ := hE
  have hBody : Body I hI inv a0 a1 a2 a3 b0 b1 b2 b3 base g0 p := ⟨kk, hkk, hpc, hInv⟩
  obtain ⟨hreg, htge, hirq⟩ := hHost
  -- the interrupt entry: receipt (ELR, frame) and outcome (views)
  obtain ⟨el, rec, -, hel3, hElT, hrec, -, -, -⟩ := Exit.card_exit_irq I hI inv
    a0 a1 a2 a3 b0 b1 b2 b3 g0 hS4 kk hkk p t hInv (Or.inl htge) hc hel
  obtain ⟨cls, hint, hhcr⟩ := exit_of_body I hI inv hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t hBody
    (Or.inl htge) hc hel
  have hlow : t.regs.PSTATE.EL ≠ 3#2 := (irq_of_bodyV I hI inv hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0
    p t ⟨hBody, hreg, htge, hirq⟩ ⟨hc, hel0, hel⟩).1
  obtain ⟨-, c0, acc, H, -, -, -, -, -, -, hSX⟩ := hInv
  have hbt0 : p.regs.PSTATE.BTYPE = 0#2 := hSX.2.2.2.2.2.2.2.2
  have ho : featureAt (seeReset p).regs .FEAT_RME = false := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;>
      exact IsaWitness.Std.Leak.AtEL.Irq.rmeOff_of_cfgAt hs.cfg
  have hvT := IsaWitness.Std.Leak.AtEL.Irq.view_of_interrupt hint H.ready.el0 H.ready.aarch64 ho
    hreg hlow hhcr
  -- XView at s'
  obtain ⟨hCode, -, hA, hBb, hpa, hpb, -, hbase⟩ := hX
  obtain ⟨hCt, hDt⟩ := x_of_views hvT hCode (fun i hi => ⟨(hA i hi).1, (hBb i hi).1⟩)
  obtain ⟨hCs, hDs⟩ := x_of_viewKept base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 hFc hv hCt hDt hRX
  obtain ⟨hCs', hDs'⟩ := x_of_views (fun x => views_seeReset s' x) hCs hDs
  have hXs : XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s' :=
    ⟨hCs', hCE.rdd,
      fun i hi => ⟨(hDs' i hi).1, hCE.leafA i hi (by rw [(hDs' i hi).1]; rfl)⟩,
      fun i hi => ⟨(hDs' i hi).2, hCE.leafB i hi (by rw [(hDs' i hi).2]; rfl)⟩,
      hpa, hpb, hCE.walks, hbase⟩
  -- registers
  obtain ⟨q, d, hRd, hr, hsp, -, -, -, hfp, -, -⟩ := hrec
  have hqbt : q.psr.extractLsb' 10 2 = 0#2 := by
    rw [psr_btype (seeReset p) H.ready.aarch64 H.ready.aa64el0 q.psr hRd.1]
    have : (seeReset p).regs.PSTATE.BTYPE = 0#2 := hbt0
    split <;> simp [this]
  have hspT : spsrAt t.regs = entrySpsr q rec d := by
    rcases hel3 with rfl | rfl | rfl <;> simp [spsrAt, hElT] <;> exact hsp
  have hpcT : elrAt t.regs = (seeReset p).regs._PC := by
    rcases hel3 with rfl | rfl | rfl <;> simp [elrAt, hElT] <;> exact hr
  have hne : t.regs.PSTATE.EL ≠ 0#2 := hel
  have hk := entryKept_of_receipt (extra := [.bBitVec_64 .HCR_EL2]) hel3 (by decide) hfp
  simp only [entryKept, Prod.mk.injEq] at hk
  obtain ⟨-, hgp, -⟩ := hk
  have hR := hv.1
  have epc := congrArg (fun r => r.pc) hR
  have egp := congrArg (fun r => r.gpr) hR
  simp only [userSide, userRegs, projRegs, hel', hne, beq_self_eq_true, ↓reduceIte,
    beq_iff_eq] at epc egp
  have ebt := congrArg (fun r => r.btype) hR
  simp only [userSide, userRegs, hel', hne, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at ebt
  refine ⟨hel', ?_, ?_, ?_, hXs⟩
  · rw [epc, hpcT]; rfl
  · have h1 : s'.regs.gpr = t.regs.gpr := by
      first
        | exact Vector.ext (fun i hi => congrFun egp ⟨i, hi⟩)
        | (apply Vector.ext; intro i hi; exact congrFun egp ⟨i, hi⟩)
        | (funext i; exact congrFun egp i)
    rw [h1, hgp]
    rfl
  · rw [ebt, hspT, entrySpsr_btype q rec d hqbt, hbt0]

include hS4 in
/-- **F2, resume frame (SP_EL0, FPCR, FPSR, TPIDR_EL0, TPIDRRO_EL0).** At a resume of the card
thread after a kernel entry from a body state `p`, the resume target's stack pointer, FP control and
status, and both TLS registers are `p`s: the entry receipt keeps them (`entryKept_of_receipt`), and
`ViewKept` keeps the user registers from the entry state `t` to `s'`.

NOT covered (Doug 19:49Z, citable v1): `d8`-`d15` (`vlow`) across an interrupt/resume. The receipt's
footprint covers all of `_Z`. OPEN follow-up: `MaybeZeroSVEUppers` keeps `Z[i]` bits 0..127,
threaded through the entry. Over the card's own cycles the frame covers them. -/
theorem hRes_user_frame {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {F : VA → Prop} (base : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : OSWitness.Linux.LinuxK)
    (p t s' : State) (k' : OSWitness.Linux.LinuxK)
    (hB : BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
      base g0 p)
    (hE : EntryStep real p t)
    (hv : ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s')) :
    (abiView (userSide s')).sp = (abiView (userSide p)).sp ∧
      (abiView (userSide s')).fpcr = (abiView (userSide p)).fpcr ∧
      (userSide s').regs.fpStatus = (userSide p).regs.fpStatus ∧
      (userSide s').regs.tlsRW = (userSide p).regs.tlsRW ∧
      (userSide s').regs.tlsRO = (userSide p).regs.tlsRO := by
  obtain ⟨⟨kk, hkk, -, hInv, -⟩, hHost⟩ := hB
  obtain ⟨hc, -, hel⟩ := hE
  obtain ⟨-, htge, -⟩ := hHost
  obtain ⟨el, rec, -, hel3, -, hrec, -, -, -⟩ := Exit.card_exit_irq I hI inv
    a0 a1 a2 a3 b0 b1 b2 b3 g0 hS4 kk hkk p t hInv (Or.inl htge) hc hel
  obtain ⟨q, d, -, -, -, -, -, -, hfp, -, -⟩ := hrec
  have hk := entryKept_of_receipt (extra := [.bBitVec_64 .HCR_EL2]) hel3 (by decide) hfp
  simp only [entryKept, Prod.mk.injEq] at hk
  obtain ⟨hsp, -, hfpcr, hfpsr, hrw, hro⟩ := hk
  have hR := hv.1
  have esp := congrArg (fun r => r.sp) hR
  have efc := congrArg (fun r => r.fpControl) hR
  have efs := congrArg (fun r => r.fpStatus) hR
  have erw := congrArg (fun r => r.tlsRW) hR
  have ero := congrArg (fun r => r.tlsRO) hR
  simp only [userSide, userRegs, projRegs] at esp efc efs erw ero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show s'.regs.SP_EL0 = p.regs.SP_EL0
    rw [esp, hsp]; rfl
  · show s'.regs.FPCR = p.regs.FPCR
    rw [efc, hfpcr]; rfl
  · show s'.regs.FPSR = p.regs.FPSR
    rw [efs, hfpsr]; rfl
  · show s'.regs.bank_BitVec_64 .TPIDR_EL0 = p.regs.bank_BitVec_64 .TPIDR_EL0
    rw [erw, hrw]; rfl
  · show s'.regs.bank_BitVec_64 .TPIDRRO_EL0 = p.regs.bank_BitVec_64 .TPIDRRO_EL0
    rw [ero, hro]; rfl

include hS4 in
/-- **F4, resume PSTATE (DIT, SSBS)** (Doug's CardFrame yes, 21:05Z; for `PreservedV1`). At a resume
of the card thread after a kernel entry from a body state `p`, the resume target's `DIT` and `SSBS`
(the view's, from `PSTATE` at EL0) are `p`s when the feature is implemented, else zero: the entry
saves them in SPSR bits 24 / 12 (`psr_dit` / `psr_ssbs`, kept by `entrySpsr_bit`), and `ViewKept`
keeps the user view from the entry state `t` (EL ≠ 0, so its view reads that SPSR) to `s'`. On
GB10 both features are implemented (`GB10Data`); `hRes_user_ditSsbs_of` takes that as premises. -/
theorem hRes_user_ditSsbs {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {tidOf : Nat → Nat} {main : Nat} {F : VA → Prop} (base : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : OSWitness.Linux.LinuxK)
    (p t s' : State) (k' : OSWitness.Linux.LinuxK)
    (hB : BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
      base g0 p)
    (hE : EntryStep real p t)
    (hev : (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k'))
    (hv : ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s')) :
    (abiView (userSide s')).dit =
        (if featureAt p.regs .FEAT_DIT then (abiView (userSide p)).dit else 0#1) ∧
      (abiView (userSide s')).ssbs =
        (if featureAt p.regs .FEAT_SSBS then (abiView (userSide p)).ssbs else 0#1) := by
  have hel' : s'.regs.PSTATE.EL = 0#2 :=
    OSWitness.Standard.V1ResumeEl0.linuxOS_resume_el0 hev
  obtain ⟨⟨kk, hkk, -, hInv, -⟩, hHost⟩ := hB
  obtain ⟨hc, -, hel⟩ := hE
  obtain ⟨-, htge, -⟩ := hHost
  obtain ⟨el, rec, -, hel3, hElT, hrec, -, -, -⟩ := Exit.card_exit_irq I hI inv
    a0 a1 a2 a3 b0 b1 b2 b3 g0 hS4 kk hkk p t hInv (Or.inl htge) hc hel
  obtain ⟨-, c0, acc, H, -⟩ := hInv
  obtain ⟨q, d, hRd, -, hsp, -⟩ := hrec
  have hspT : spsrAt t.regs = entrySpsr q rec d := by
    rcases hel3 with rfl | rfl | rfl <;> simp [spsrAt, hElT] <;> exact hsp
  have hne : t.regs.PSTATE.EL ≠ 0#2 := hel
  have hp0 : p.regs.PSTATE.EL = 0#2 := H.ready.el0
  have hR := hv.1
  have edit := congrArg (fun r => r.dit) hR
  have essbs := congrArg (fun r => r.ssbs) hR
  simp only [userSide, userRegs, hel', hne, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    at edit essbs
  have hdit := psr_dit (seeReset p) H.ready.aarch64 H.ready.aa64el0 q.psr hRd.1
  have hssbs := psr_ssbs (seeReset p) H.ready.aarch64 H.ready.aa64el0 q.psr hRd.1
  refine ⟨?_, ?_⟩
  · simp only [abiView, userSide, userRegs, hel', hp0, beq_self_eq_true, ↓reduceIte]
    rw [edit, hspT, entrySpsr_bit q rec d 24 (by decide) (by decide) (by decide), hdit]
    rfl
  · simp only [abiView, userSide, userRegs, hel', hp0, beq_self_eq_true, ↓reduceIte]
    rw [essbs, hspT, entrySpsr_bit q rec d 12 (by decide) (by decide) (by decide), hssbs]
    rfl

include hS4 in
/-- `hRes_user_ditSsbs` with FEAT_DIT and FEAT_SSBS implemented (GB10: `GB10Data`): the resume
target's `DIT` and `SSBS` are `p`s (`PreservedV1`'s `dit`, `ssbs` conjuncts across a resume). -/
theorem hRes_user_ditSsbs_of {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {tidOf : Nat → Nat} {main : Nat} {F : VA → Prop} (base : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : OSWitness.Linux.LinuxK)
    (p t s' : State) (k' : OSWitness.Linux.LinuxK)
    (hB : BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
      base g0 p)
    (hE : EntryStep real p t)
    (hev : (linuxOS vvar vdso fa).Event p t k (tidOf main) (.resume s' (tidOf main) k'))
    (hv : ViewKept (linuxOS vvar vdso fa) F k (userSide t) k' (userSide s'))
    (hdit : featureAt p.regs .FEAT_DIT = true) (hssbs : featureAt p.regs .FEAT_SSBS = true) :
    (abiView (userSide s')).dit = (abiView (userSide p)).dit ∧
      (abiView (userSide s')).ssbs = (abiView (userSide p)).ssbs := by
  obtain ⟨h1, h2⟩ :=
    hRes_user_ditSsbs (hS4 := hS4) (hB := hB) (hE := hE) (hev := hev) (hv := hv)
  rw [hdit] at h1
  rw [hssbs] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

end CertiFFI.Generic.Card.LessThanBit
