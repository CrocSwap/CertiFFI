/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferCT
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitnessSecret
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryBridge
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Close
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.CallNoSee
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.ModelCallsNoSee
public import CertiFFI.Card.Rules.Release.Export.CanonDraws
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-! # `LessThanBit.CT0EntryWitness`: condition (A)'s hypotheses hold jointly (reviewer-2 MED-1)

One state where every hypothesis of `CT0EntryBridge.condA` holds for the same `sec` and `r0`:
the seal witness `LtbSealWitness.stS` (base and `lb` `0x80`, `pa = pb = 0`, image `imgW`, whose
`CardEntryU` / `CardEntryS` are `cardEntryU_stS` / `cardEntryS_stS`), with
* `secW := [0x20008, 0x20028)`: the read PAs of the 32 limb bytes (`readPA_stS`: VA `i` reads PA
  `0x20000 + i`);
* `r0 := stS.regs` (`WalkBase` by reflexivity).
The code words fetch at PA `0x20080 + 4 j` (`fetchPA_stS`), outside `secW`; every walk reads
below `0x4000` (`tablesPublic_stS`), outside `secW`; `QuietPend` holds at `stS` (`quietPend_stS`).
`condA_witness` applies `condA` to them at the SveV1Closed instance (as `CT0Close.ct0C_closed`).

Witness note (reviewer-2 LOW (d)): `pa = pb = 0`, so both operands are the same object and
`hLimbA` / `hLimbB` are one fact in `condA_witness`.
The paired model in `distinct_condA` below checks distinct operands at `0` and `0x40`.
`pa` and `pb` are not free at `stS`: `CardEntryU` ties them to `x0` and `x1`, both `0` there.
Witness note (reviewer-2 LOW-1): the limb bytes (PA `0x20008 …`) sit on the SAME physical page as
the code (PA `0x20080 …`). `CodePAs` is byte-level, so the witness is valid, but this is a
model-level layout. D-CT0LAYOUT excludes code-page sharing. The same limitation applies to
the paired model, as `distinct_controls` shows for all 140 code bytes. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

theorem limb_stS : ∀ i, i < 32 → ∀ c, Translate.cfgAt stS (0#64 + 8 + BitVec.ofNat 64 i) = some c →
    ∀ q u, Translate.okResult (Translate.translate c (Translate.memOf stS)
      { fetch := false, read := true, write := false, aligned := true }
      (0#64 + 8 + BitVec.ofNat 64 i)) = some (q, u) → secW q.toNat := by
  intro i hi c hc q u h
  have e : (0#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e] at hc h
  have hq := readPA_stS (8 + i) (by omega) c hc q u h
  subst hq
  show secW (0x20000 + (8 + i))
  unfold secW; omega

theorem codePAs_stS : CodePAs 0x80#64 secW stS := by
  intro j hj c hc pa u h i hi
  have hp := fetchPA_stS j hj c hc pa u h
  subst hp
  show ¬ secW (0x20080 + 4 * j + i)
  unfold secW; omega

theorem tables_stS : IsaWitness.Release.TwoRun.TablesPublic (fun p => ¬ secW p)
    { stS with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs stS.regs none } :=
  tablesPublic_stS _ (fun p hp => by unfold secW; omega)

theorem walkBase_stS : WalkBase stS.regs stS := by
  unfold WalkBase
  exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- **Condition (A) at the joint witness** (reviewer-2 MED-1): every hypothesis of `condA` holds at
`stS` for `secW` and `stS.regs`, so its conclusion does. -/
theorem condA_witness :
    CardEntryC CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0 CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0
      (real := Rat) 0x80#64 0#64 0#64 secW stS ∧
    LtbScope 0x80#64 0#64 0#64 secW stS.regs 0 stS :=
  CT0EntryBridge.condA (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0)
    (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (real := Rat)
    (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
    (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
    (hClean := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean
      (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0)
      (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0))
    (hDraws := CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe
      (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0)
      (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) Rat)
    _ _ _ _ _ _ _ _ _ _ _ _ _ imgW secW stS.regs stS
    cardEntryU_stS cardEntryS_stS CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el
    limb_stS limb_stS codePAs_stS tables_stS (by decide) (by decide) quietPend_stS walkBase_stS

open CertiFFI.Card.Rules.Release.Export.SveV1Closed (I0 hI0)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK secK)

/-- Apply condition A at both of the distinct-object model starts. Their
limbs and code occupy different bytes on a shared physical page. This
does not establish the deployment's D-CT0LAYOUT. -/
theorem distinct_condA (k : Bool) :
    CardEntryC I0 hI0 (real := Rat) 0x80#64 0#64 0x40#64 secK (stK k) ∧
    LtbScope 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0 (stK k) := by
  rw [← EntryTransfer.exact_sec k]
  exact CT0EntryBridge.condA_exact I0 hI0 (real := Rat)
    CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    (EntryTransfer.ct_user k) (EntryTransfer.ct_system k)
    ((EntryTransfer.code_exclusion _ _ _ _).mp (EntryTransfer.code_collision k).1)
    (by decide) (by decide) CT0WF.quiet (CT0Entry.walkBase_stK k)

/-- Both paired entries reject a one-byte shift of either object and a
secret classification on any single code byte. The positive entries and
the shared physical page also show why byte exclusion cannot supply the
deployment rule excluding code-page sharing. -/
theorem distinct_controls (k : Bool) (n : Nat) (hn : n < 140) :
    CardEntryC I0 hI0 (real := Rat) 0x80#64 0#64 0x40#64 secK (stK k) ∧
    (¬ CardEntryC I0 hI0 (real := Rat) 0x80#64 1#64 0x40#64 secK (stK k)) ∧
    (¬ CardEntryC I0 hI0 (real := Rat) 0x80#64 0#64 0x41#64 secK (stK k)) ∧
    (¬ CardEntryC I0 hI0 (real := Rat) 0x80#64 0#64 0x40#64
      (fun p => secK p ∨ p = 0x20080 + n) (stK k)) ∧
    (∀ o : Nat, o = 0 ∨ o = 0x40 → ∀ i < 32,
      secK (0x20000 + (o + 8 + i)) ∧
      (0x20000 + (o + 8 + i)) / 4096 = (0x20080 + n) / 4096) := by
  refine ⟨(distinct_condA k).1, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · exact (by decide : (1#64).toNat % 8 ≠ 0) h.2.2.2.1
  · exact (by decide : (0x41#64).toNat % 8 ≠ 0) h.2.2.2.2
  · exact (CT0Run.codePAs_iff k _).mp h.2.1 n hn (.inr rfl)
  · intro o ho i hi
    exact ⟨
      EntryTransfer.necessary_byte k o ho i hi (EntryTransfer.missing_byte k o ho i hi).1, by omega⟩

/-- The two secret choices agree publicly. Shifting only the second
run's x0 by eight preserves alignment but fails public agreement. -/
theorem public_pointer :
    IsaWitness.Std.TwoRun.Low (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0).lab
      (stK true) (stK false) ∧
    ¬ IsaWitness.Std.TwoRun.Low (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0).lab
      (stK true) { stK false with regs := { (stK false).regs with gpr := (stK false).regs.gpr.set 0 8#64 } } := by
  refine ⟨slow_stK.1, fun h => ?_⟩
  have eq := IsaWitness.Std.agree_gpr h.regs 0
    (show Loc.gpr 0 ∈ ltbPub 0 by decide +kernel)
  exact (by decide : (0#64 : BitVec 64) ≠ 8#64) eq

/-- **The CT0 claim's non-vacuity witness** (Doug D2084, the claims.tsv witness of
`CT0Close.ct0C_closed`): the type `#phasec_witness` generates from `CT0LessThanBitC`. The CT0
witness pair `stK true` / `stK false` (`CT0Run.ct0C_nonvacuous`: related by the entry label, both
`CardEntryC`, equal registers outside user content, both run 35 cycles) at `0x80, 0, 0x40, secK,
r0K`, and the claim's conclusion there by `ct0C_closed`. The two scopes and both entries come from `condA_pair` using public equality and a single code exclusion. -/
theorem ct0C_witness :
    ∃ (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : ArmFull.Regs), True ∧
      ∃ (s s' t : State)
        (_ : IsaWitness.Std.TwoRun.SLow (ltbLab base pa pb sec r0 0) s s')
        (_ : CardEntryC CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0
          CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0 (real := Rat) base pa pb sec s)
        (_ : CardEntryC CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0
          CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0 (real := Rat) base pa pb sec s')
        (_ : IsaWitness.Std.Leak.UserContentRegsEq s.regs s'.regs)
        (_ : RunG (UserCycle Rat Words.invNoLs64) 35 s t) (t' : State),
        RunG (UserCycle Rat Words.invNoLs64) 35 s' t' ∧
          IsaWitness.Std.TwoRun.SameObs IsaWitness.Std.Leak.eraseValue s t s' t' ∧
          t.regs._PC = s.regs.gpr[30] ∧ t'.regs._PC = t.regs._PC ∧
          IsaWitness.Std.TwoRun.Low (ltbLab base pa pb sec r0 35).lab t t' := by
  obtain ⟨hLow, hU, ⟨t, hR, -⟩, -⟩ := CT0Run.ct0_runs_discharged
    (I := CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0)
    (hI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0) (real := Rat)
  have pair := CT0EntryBridge.condA_pair I0 hI0 (real := Rat)
    CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    (EntryTransfer.ct_user true) (EntryTransfer.ct_user false)
    (EntryTransfer.ct_system true) (EntryTransfer.ct_system false)
    (EntryTransfer.code_collision true).1 (by decide) (by decide)
    CT0WF.quiet CT0WF.quiet (CT0Entry.walkBase_stK true) (CT0Entry.walkBase_stK false)
    (by rw [EntryTransfer.exact_sec]; exact hLow.1)
  rw [EntryTransfer.exact_sec true] at pair
  obtain ⟨_, hL, hE, hE'⟩ := pair
  obtain ⟨t', h⟩ := CT0Close.ct0C_closed 0x80#64 0#64 0x40#64 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK CT0Entry.r0K _ _ t
    hL hE hE' hU hR
  exact ⟨_, _, _, _, _, trivial, _, _, t, hL, hE, hE', hU, hR, t', h⟩

open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

/-- Joint input to EntryTransfer.after_cycle at the first cycle of the distinct-operand
model run. The witness uses the code page for the data and does not supply D-CT0LAYOUT. -/
theorem first_cycle_input :
    CardEntryC SveV1Closed.I0 SveV1Closed.hI0 (real := Rat) 0x80#64 0#64 0x40#64 secK (stK true) ∧
    ∃ c acc sF t, Start Rat Words.invNoLs64 (stK true) c acc (words 0) sF ∧
      FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words 0) ∧
      UserCycle Rat Words.invNoLs64 (stK true) t := by
  obtain ⟨-, entry, -, -, ⟨_, run⟩, -⟩ := CT0Run.ct0C_nonvacuous
    (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) (real := Rat)
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, inv, -⟩ := entry.1
  obtain ⟨c, acc, sF, start⟩ := start_of_ready SveV1Closed.I0 SveV1Closed.hI0
    Words.invNoLs64 _ _ _ _ _ _ _ _ 0 (stK true) inv.2
  cases run with
  | succ step _ =>
    exact ⟨entry, c, acc, sF, _, start, CardJoinKit.formAvoidsOkPL_append_drop
      (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all 0 (by decide))), step⟩

/-- Mutating only the pending branch type at that successor destroys the step. -/
theorem first_cycle_pending :
    ∃ t bad : State, UserCycle Rat Words.invNoLs64 (stK true) t ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      bad = { t with regs := Register.BTypeNext.set 1#2 t.regs } ∧
      ¬ UserCycle Rat Words.invNoLs64 (stK true) bad := by
  obtain ⟨-, _, _, _, t, start, avoid, step⟩ := first_cycle_input
  have zero := (EntryTransfer.after_cycle start avoid step).2.1
  refine ⟨t, _, step, zero, rfl, fun h => ?_⟩
  have bad : (1#2 : BitVec 2) = 0#2 := (EntryTransfer.after_cycle start avoid h).2.1
  cases bad

/-- Exercise the raw instruction arm at word zero. Replacing the latched
encoding at that EL0 successor loses even the raw Sail step. -/
theorem first_sail_encoding :
    ∃ t bad : State, OSWitness.Machine.SailCycleV42 Rat (stK true) t ∧
      t.regs.PSTATE.EL = 0#2 ∧ t.regs.«__ThisInstrEnc» ≠ .__T16 ∧
      bad = { t with regs := Register.__ThisInstrEnc.set .__T16 t.regs } ∧
      bad.regs.PSTATE.EL = 0#2 ∧ ¬ OSWitness.Machine.SailCycleV42 Rat (stK true) bad := by
  obtain ⟨entry, _, _, _, t, -, -, step⟩ := first_cycle_input
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, inv, -⟩ := entry.1
  have el := step.2.2.2
  have good := EntryTransfer.after_sail (p := stK true) (t := t) (by decide) inv.2 step.1 el
  let bad := { t with regs := Register.__ThisInstrEnc.set .__T16 t.regs }
  refine ⟨t, bad, step.1, el, good.2.2, rfl, el, fun h => ?_⟩
  exact (EntryTransfer.after_sail (by decide) inv.2 h el).2.2 rfl

/-- The first model cycle clears the pending field and transfers its
previous value to BTYPE. A changed live BTYPE alone loses the raw step
while the zero pending field and EL0 are retained. -/
theorem first_sail_btype :
    ∃ t bad : State, OSWitness.Machine.SailCycleV42 Rat (stK true) t ∧
      t.regs.PSTATE.BTYPE = 0#2 ∧ Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      bad = { t with regs := { t.regs with PSTATE := { t.regs.PSTATE with BTYPE := 1#2 } } } ∧
      bad.regs.PSTATE.EL = 0#2 ∧ Register.BTypeNext.get (seeReset bad).regs = 0#2 ∧
      ¬ OSWitness.Machine.SailCycleV42 Rat (stK true) bad := by
  obtain ⟨entry, _, _, _, t, start, _, step⟩ := first_cycle_input
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, inv, _⟩ := entry.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, fetched, aligned, _⟩ := inv.2
  have check (u : State) := EntryTransfer.branch_after_fetched (t := u) start fetched aligned
    (nonRaiser_words 0 (by decide))
    (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all 0 (by decide)))
    (by decide +kernel)
  have el := step.2.2.2
  obtain ⟨live, pending⟩ := check t step.1 el
  have zero := (EntryTransfer.ct_system true).btypeNext
  let bad := { t with regs := { t.regs with PSTATE := { t.regs.PSTATE with BTYPE := 1#2 } } }
  refine ⟨t, bad, step.1, live.trans zero, pending, rfl, el, pending, fun h => ?_⟩
  exact (by decide : (1#2 : BitVec 2) ≠ 0#2) ((check bad h el).1.trans zero)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
