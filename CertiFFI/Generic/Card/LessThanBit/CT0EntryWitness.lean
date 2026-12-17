/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0EntryBridge
public import CertiFFI.Generic.Card.LessThanBit.CT0Close
public import CertiFFI.Generic.Card.LessThanBit.Witness
public import IsaWitness.Release.Export.LtbSealWitnessCT0
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Step.Export.CallNoSee
public import IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
public import IsaWitness.Release.Export.CanonDraws
public import Sail.AbstractRealRat
public import IsaWitness.Release.Export.SveV1Closed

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
`hLimbA` / `hLimbB` are one fact here; the deployment's distinct-operand case is not exercised.
`pa` and `pb` are not free at `stS`: `CardEntryU` ties them to `x0` and `x1`, both `0` there.
Witness note (reviewer-2 LOW-1): the limb bytes (PA `0x20008 …`) sit on the SAME physical page as
the code (PA `0x20080 …`). `CodePAs` is byte-level, so the witness is valid, but this is a
model-level layout, not the deployment layout (D-CT0LAYOUT excludes code-page sharing). -/

@[expose] public noncomputable section
namespace CertiFFI.Generic.Card.LessThanBit.CT0EntryWitness
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Generic.Card.LessThanBit
open IsaWitness.Release.Export.LtbSealWitness (stS)
open IsaWitness.Release.Export.LtbSealWitnessCT0

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_Regime
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- The witness's secret set: the 32 limb bytes' PAs. -/
def secW (q : Nat) : Prop := 0x20008 ≤ q ∧ q < 0x20028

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
    CardEntryC IsaWitness.Release.Export.SveV1Closed.I0 IsaWitness.Release.Export.SveV1Closed.hI0
      (real := Rat) 0x80#64 0#64 0#64 secW stS ∧
    LtbScope 0x80#64 0#64 0#64 secW stS.regs 0 stS :=
  CT0EntryBridge.condA (I := IsaWitness.Release.Export.SveV1Closed.I0)
    (hI := IsaWitness.Release.Export.SveV1Closed.hI0) (real := Rat)
    (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
    (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
    (hClean := IsaWitness.Release.Export.CanonDraws.canon_seeClean
      (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0))
    (hDraws := IsaWitness.Release.Export.CanonDraws.canon_drawsSafe
      (I := IsaWitness.Release.Export.SveV1Closed.I0)
      (hI := IsaWitness.Release.Export.SveV1Closed.hI0) Rat)
    _ _ _ _ _ _ _ _ _ _ _ _ _ imgW secW stS.regs stS
    cardEntryU_stS cardEntryS_stS IsaWitness.Release.Export.LtbSealWitness.el
    limb_stS limb_stS codePAs_stS tables_stS (by decide) (by decide) quietPend_stS walkBase_stS

end CertiFFI.Generic.Card.LessThanBit.CT0EntryWitness
