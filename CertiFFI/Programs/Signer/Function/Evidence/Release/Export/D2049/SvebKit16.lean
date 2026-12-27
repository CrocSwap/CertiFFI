/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16Defs
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAvoid
public import CertiFFI.Card.Bridge.Release.Export.TwoRunSeeReset
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
/-!
# `Release.Export.D2049.SvebKit16`: D2049 joint witnesses, TwoRun card-interface rows

phasec card-interface exports of `TwoRunSeeReset`, `TwoRunRegAgree`, `TwoRunCycleKeep` and
`TwoRunLdpScope`. Two-run rows at lessThanBit's CT0 pair `stK true` / `stK false` (one program,
two secret limb values, `LtbCt0Witness.limbs_differ`): the label `labK` makes public the rebuild
locations and every byte outside the limbs (`LtbCt0Witness.secK`), with the EL0 invariant; fetch
readiness and public tables by `LtbCt0Witness.fetchReady_stK` and `LtbCt0Witness.tablesPublic_stK`.
Single-run rows across W11's real ADD user cycle (`S3HypFullGBundles.w11Bundle`): the rebuild
frame `next_agree`, and `cycle_keeps_outside` over `rebuildLocs` plus one `Signal`,
`Vector_Bool_32` and `Option_InterruptID` register (`outLocs`). `regime_keep` at the CT0 two-word
line (`LineCertS3.w_rebuild_of_next`, word 1's fetch configuration). Statements are the
generated joint types.
-/
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-- `labK` is a real label (reviewer-2 LOW-A): its public memory is not constant, address `0` is
public and the secret limb byte at `0x20008` (`LtbCt0Witness.limbs_differ`) is not. -/
theorem pubK_nonconst : pubK 0 ∧ ¬ pubK 0x20008 := by
  simp only [pubK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK]; omega

private theorem labK_nonconst : _root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16.labK.pubMem 0 ∧ ¬ _root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16.labK.pubMem 0x20008 :=
  pubK_nonconst

/-- The CT0 pair is low under `labK` (memories differ only in the limbs). -/
theorem lowK : Low labK (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK false) :=
  ⟨CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_refl _ _,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK_choice true false,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK_occ true false,
    fun p hp => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.mem_stK_low true false p hp,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.el⟩

/-- The CT0 pair is `SLow` under `slabK`. -/
theorem slowK : SLow slabK (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK false) :=
  ⟨lowK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.el⟩

section Closed
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

/-- The S3 hypothesis at the CT0 entry (as `LineCertS3`'s entry facts give it). -/
theorem hypK : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory
      (seeReset CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.s0) c acc := by
  open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 in
  have N := next0
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hpa := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset s0) hoa
  obtain ⟨hW, -, tr, res⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn os_s0.memCfg N.hal hpa
    N.hcode N.hcls N.hldxp N.himp N.hesb N.h357 (fun h => absurd h (by rw [ls64_s0]; decide))
    (fun _ _ h => h)
  have hr := run_s0
  exact ⟨c, acc, OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG
    ⟨chip_s0, os_s0, hW, ⟨hr.el0, hr.aarch64, hr.seeClean, hr.noTx, hacc, tr, res,
      hr.hnoReset, hr.hnoIllegal⟩⟩⟩

end Closed

/-- D2049 joint witness of: TwoRun.low_seeReset. -/
theorem w_low_seeReset :
    Exists fun {L : IsaWitness.Std.TwoRun.Lab} => Exists fun {L₀ :
    IsaWitness.Std.TwoRun.Lab} => And (∀ (l : IsaWitness.Std.Loc), List.instMembership.mem
    L₀.pub l → List.instMembership.mem L.pub l) (And (∀ (a : Nat), L₀.pubMem a → L.pubMem
    a) (And (∀ (r : ArmFull.Regs), L.inv r → L₀.inv (ArmFull.Register.SEE.set (-1) r))
    (Exists fun {s : IsaWitness.Std.State} => Exists fun {s' : IsaWitness.Std.State} =>
    IsaWitness.Std.TwoRun.Low L s s'))) := by
  exact ⟨labK, labK, fun _ h => h, fun _ h => h, fun _ h => h, _, _, lowK⟩

/-- D2049 joint witness of: TwoRun.slow_seeReset. -/
theorem w_slow_seeReset :
    Exists fun {S : IsaWitness.Std.TwoRun.SLab} => Exists fun {S₀ :
    IsaWitness.Std.TwoRun.SLab} => And (∀ (l : IsaWitness.Std.Loc),
    List.instMembership.mem S₀.lab.pub l → List.instMembership.mem S.lab.pub l) (And (∀ (a
    : Nat), S₀.lab.pubMem a → S.lab.pubMem a) (And (∀ (r : ArmFull.Regs), S.lab.inv r →
    S₀.lab.inv (ArmFull.Register.SEE.set (-1) r)) (And (∀ (s : IsaWitness.Std.State),
    S.sinv s → S₀.sinv (IsaWitness.Std.Cycle.seeReset s)) (Exists fun {s :
    IsaWitness.Std.State} => Exists fun {s' : IsaWitness.Std.State} =>
    IsaWitness.Std.TwoRun.SLow S s s')))) := by
  exact ⟨slabK, slabK, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, _, _, slowK⟩

/-- D2049 joint witness of: TwoRun.slow_seeReset_same. -/
theorem w_slow_seeReset_same :
    Exists fun {S : IsaWitness.Std.TwoRun.SLab} => And (∀ (r : ArmFull.Regs), S.lab.inv r
    → S.lab.inv (ArmFull.Register.SEE.set (-1) r)) (And (∀ (s : IsaWitness.Std.State),
    S.sinv s → S.sinv (IsaWitness.Std.Cycle.seeReset s)) (Exists fun {s :
    IsaWitness.Std.State} => Exists fun {s' : IsaWitness.Std.State} =>
    IsaWitness.Std.TwoRun.SLow S s s')) := by
  exact ⟨slabK, fun _ h => h, fun _ h => h, _, _, slowK⟩

/-- D2049 joint witness of: TwoRun.hsee_of_seeReset. -/
theorem w_hsee_of_seeReset :
    Exists fun {L : Nat → IsaWitness.Std.TwoRun.SLab} => Exists fun {L₀ : Nat →
    IsaWitness.Std.TwoRun.SLab} => Exists fun {N : Nat} => And (∀ (i : Nat), instLTNat.lt
    i N → ∀ (l : IsaWitness.Std.Loc), List.instMembership.mem (L₀ i).lab.pub l →
    List.instMembership.mem (L i).lab.pub l) (And (∀ (i : Nat), instLTNat.lt i N → ∀ (a :
    Nat), (L₀ i).lab.pubMem a → (L i).lab.pubMem a) (And (∀ (i : Nat), instLTNat.lt i N →
    ∀ (r : ArmFull.Regs), (L i).lab.inv r → (L₀ i).lab.inv (ArmFull.Register.SEE.set (-1)
    r)) (And (∀ (i : Nat), instLTNat.lt i N → ∀ (s : IsaWitness.Std.State), (L i).sinv s →
    (L₀ i).sinv (IsaWitness.Std.Cycle.seeReset s)) (Exists fun (i : Nat) => And
    (instLTNat.lt i N) (Exists fun (s : IsaWitness.Std.State) => Exists fun (s' :
    IsaWitness.Std.State) => IsaWitness.Std.TwoRun.SLow (L i) s s'))))) := by
  exact ⟨fun _ => slabK, fun _ => slabK, 1, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, 0, by decide, _, _, slowK⟩

/-- D2049 joint witness of: TwoRun.hsee_of_seeReset_same. -/
theorem w_hsee_of_seeReset_same :
    Exists fun {L : Nat → IsaWitness.Std.TwoRun.SLab} => Exists fun {N : Nat} => And (∀ (i
    : Nat), instLTNat.lt i N → ∀ (r : ArmFull.Regs), (L i).lab.inv r → (L i).lab.inv
    (ArmFull.Register.SEE.set (-1) r)) (And (∀ (i : Nat), instLTNat.lt i N → ∀ (s :
    IsaWitness.Std.State), (L i).sinv s → (L i).sinv (IsaWitness.Std.Cycle.seeReset s))
    (Exists fun (i : Nat) => And (instLTNat.lt i N) (Exists fun (s : IsaWitness.Std.State)
    => Exists fun (s' : IsaWitness.Std.State) => IsaWitness.Std.TwoRun.SLow (L i) s s'))) := by
  exact ⟨fun _ => slabK, 1, fun _ _ _ h => h, fun _ _ _ h => h, 0, by decide, _, _, slowK⟩

/-- D2049 joint witness of: TwoRun.hseeR_of_seeReset. -/
theorem w_hseeR_of_seeReset :
    Exists fun {L : Nat → IsaWitness.Std.TwoRun.SLab} => Exists fun {L₀ : Nat →
    IsaWitness.Std.TwoRun.SLab} => Exists fun {N : Nat} => And (∀ (i : Nat), instLTNat.lt
    i N → ∀ (l : IsaWitness.Std.Loc), List.instMembership.mem (L₀ i).lab.pub l →
    List.instMembership.mem (L i).lab.pub l) (And (∀ (i : Nat), instLTNat.lt i N → ∀ (a :
    Nat), (L₀ i).lab.pubMem a → (L i).lab.pubMem a) (And (∀ (i : Nat), instLTNat.lt i N →
    ∀ (r : ArmFull.Regs), (L i).lab.inv r → (L₀ i).lab.inv (ArmFull.Register.SEE.set (-1)
    r)) (And (∀ (i : Nat), instLTNat.lt i N → ∀ (s : IsaWitness.Std.State), (L i).sinv s →
    (L₀ i).sinv (IsaWitness.Std.Cycle.seeReset s)) (Exists fun (i : Nat) => And
    (instLTNat.lt i N) (Exists fun (s : IsaWitness.Std.State) => Exists fun (s' :
    IsaWitness.Std.State) => And (IsaWitness.Std.TwoRun.SLow (L i) s s')
    (IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEq s.regs s'.regs)))))) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact ⟨fun _ => slabK, fun _ => slabK, 1, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, 0, by decide, _, _, slowK,
    walkRegsEq_refl _⟩

/-- D2049 joint witness of: TwoRun.fetchReady_seeReset, TwoRunRegAgree.fetchReady_seeReset. -/
theorem w_fetchReady :
    Exists fun {pubMem : Nat → Prop} => Exists fun {s : IsaWitness.Std.State} =>
    IsaWitness.Release.TwoRun.FetchReady pubMem s := by
  have pubK_fetch : ∀ pa, pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084) → pubK pa := by
    intro pa h; simp only [pubK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK]; omega
  exact ⟨_, _, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.fetchReady_stK true pubK pubK_fetch⟩

/-- D2049 joint witness of: TwoRun.tablesPublic_seeReset. -/
theorem w_tablesPublic :
    Exists fun {pubMem : Nat → Prop} => Exists fun {s : IsaWitness.Std.State} =>
    IsaWitness.Release.TwoRun.TablesPublic pubMem s := by
  have pubK_fetch : ∀ pa, pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084) → pubK pa := by
    intro pa h; simp only [pubK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK]; omega
  exact ⟨_, _, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.tablesPublic_stK true pubK
    (fun _ h => pubK_fetch _ (.inl h))⟩

/-- D2049 joint witness of: TwoRunLdpScope.machineScope_of_ready. -/
theorem w_machineScope_of_ready :
    Exists fun {pubMem : Nat → Prop} => Exists fun {s : IsaWitness.Std.State} => And
    (IsaWitness.Release.TwoRun.FetchReady pubMem s) (Exists fun (tag : Bool) => Exists fun
    (D : ArmFull.AccessDescriptor) => Exists fun (r : ArmFull.Regs) =>
    IsaWitness.Release.TwoRun.AccRegsOk r) := by
  have pubK_fetch : ∀ pa, pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084) → pubK pa := by
    intro pa h; simp only [pubK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK]; omega
  obtain ⟨c, acc, -⟩ := hypK
  exact ⟨_, _,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.fetchReady_stK true pubK pubK_fetch, true, acc,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regsK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.nsK,
    by decide +kernel⟩

/-- D2049 joint witness of: TwoRunLdpScope.ldpScope_of_ready. -/
theorem w_ldpScope_of_ready :
    Exists fun {pubMem : Nat → Prop} => Exists fun {canon :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc :
    ArmFull.AccessDescriptor} => And (IsaWitness.Release.TwoRun.FetchReady pubMem s) (And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc) (And (Ne
    s.regs.__ThisInstrEnc ArmFull.__InstrEnc.__T16) (Exists fun (va : BitVec 64) => And
    (Eq (instHMod.hMod va.toNat 8) 0) (instLENat.le (instHAdd.hAdd va.toNat 16)
    (instHPow.hPow 2 55))))) := by
  have pubK_fetch : ∀ pa, pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084) → pubK pa := by
    intro pa h; simp only [pubK, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK]; omega
  obtain ⟨c, acc, H⟩ := hypK
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.seeReset_s0] at H
  exact ⟨_, _, _, _, _, _,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.fetchReady_stK true pubK pubK_fetch,
    H, fun h => absurd
      (congrArg (fun e => match e with | ArmFull.__InstrEnc.__T16 => true | _ => false) h)
      (by decide +kernel), 0x40#64, by decide, by decide⟩

/-- D2049 joint witness of: TwoRun.walkRegsEq_seeReset. -/
theorem w_walkRegsEq :
    Exists fun {r₁ : ArmFull.Regs} => Exists fun {r₂ : ArmFull.Regs} =>
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEq r₁ r₂ := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact ⟨st.regs, _, walkRegsEq_set_gpr (walkRegsEq_refl st.regs) 5 0x2a#64⟩

/-- D2049 joint witness of: TwoRun.agree_seeReset. -/
theorem w_agree_seeReset :
    Exists fun {pub : List IsaWitness.Std.Loc} => Exists fun {r₁ : ArmFull.Regs} => Exists
    fun {r₂ : ArmFull.Regs} => IsaWitness.Std.Agree pub r₁ r₂ := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, sF, t, -, -, -, B, hav, hcyc, -, -⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles.w11Bundle Rat
  exact ⟨_, _, _, next_agree B hav hcyc⟩

/-- D2049 joint witness of: TwoRun.see_mem_drop_xFp. -/
theorem w_see_mem_drop_xFp :
    Exists fun {pub : List IsaWitness.Std.Loc} => Exists fun (d : BitVec 5) =>
    List.instMembership.mem pub (IsaWitness.Std.Loc.bInt ArmFull.Bank_Int.SEE) := by
  exact ⟨Loc.bInt .SEE :: rebuildLocs, 0#5, List.mem_cons_self⟩

/-- D2049 joint witness of: TwoRun.inScope_seeReset. -/
theorem w_inScope_seeReset :
    Exists fun {s : IsaWitness.Std.State} => Exists fun {va : BitVec 64} => Exists fun
    {acc : ArmFull.AccessDescriptor} => Exists fun {c : IsaWitness.Std.Translate.Cfg} =>
    IsaWitness.Std.Translate.InScope s va acc c := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 Rat
  have hIn : InScope (seeReset st) (seeReset st).regs._PC acc c := by cases B.H.tr <;> assumption
  exact ⟨_, _, _, _, hIn⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16
