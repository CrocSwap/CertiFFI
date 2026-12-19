/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.S3HypFullGRows
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Sys
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
@[expose] public noncomputable section
set_option autoImplicit false

/-!
# `Release.Export.D2049.IrqwV2dKit`: D2049 witnesses for D2376 V2d (`LdpRes`)

At `IscSealWitness.stS` (the S3 start bundle's `S3HypFullG`, reach of `ldp x8, x9, [x0, #8]`):
`x0 = 0`, so the pair read is at VA 8, 8-aligned and crossing a 16-byte quantity (the
`cross_resident` shape). The case program's `.ok` run is `SvebM1b.ldp_case_run` with its read call
from `ldp_readReady` / `plannedRead_run`. `stS`'s two configurations (low and high VA halves)
are both EL2&0, decided. The reach comes through a user cycle at the witness-only carrier
`D2049.RatCarrier`.

Coverage (reviewer-2 LOW-1/LOW-2): this is the crossing shape, both halves on one page (VA 8..23,
level-3 descriptor at `0x3000`, page `0x20000`). That leaf's AF is already set (`leaf_af_set`),
so the first half's AF update is the identity and the second half's pull-back runs as the trivial
instance here. The in-quantity shape and a page-straddling pair with a non-identity AF update are
follow-ups (`stS` fixes `x0 = 0`).

`ldp_res_of_cycle`'s witness, the misaligned branch, is `IrqwFu1Kit` (V2d-FU1).
-/
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2dKit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness IsaWitness.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles Sail ArmFull
open CertiFFI.Card.Rules.Release.Export.SvebM1b (site_bti site_view site_mem ldp_readReady plannedRead_run)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscLdpArm (va_i ldpX)
open CertiFFI.Card.Rules.Release.Export.SvebLeafFlags (normalLeaf_site)
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open IsaWitness.Forms.Impl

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
  arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1
  arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved
  arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0
  arch_Fetch_Receipt_Lo32_Open

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000 in
/-- The first-half leaf at `stS` (level-3 descriptor at `0x3000`, page `0x20000`) has AF set. -/
private theorem leaf_af_set : ((Translate.cfgAt stS 0#64).all fun c =>
    (Translate.readDesc (Translate.memOf stS) c.ee 0x3000).toNat.testBit 10 &&
    c.leafBase 3 (Translate.readDesc (Translate.memOf stS) c.ee 0x3000).toNat == 0x20000) =
      true := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.mem]
  decide +kernel

set_option maxHeartbeats 1800000

/-- The configuration is EL2&0's. -/
private def isEL20 (c : Translate.Cfg) : Bool :=
  match c.regime with
  | .Regime_EL20 => true
  | _ => false

private theorem isEL20_regime (c' : Translate.Cfg) (h : isEL20 c' = true) :
    c'.regime = .Regime_EL20 := by
  unfold isEL20 at h
  revert h
  generalize c'.regime = g
  cases g <;> simp

/-- A state whose two configurations (low and high VA halves) are EL2&0 has only EL2&0 ones. -/
private theorem host_of_halves (s : State)
    (b : ((Translate.cfgAt s 0#64).all isEL20 &&
      (Translate.cfgAt s 0xFFFF000000000000#64).all isEL20) = true) :
    ∀ (x : BitVec 64) (c' : Translate.Cfg), Translate.cfgAt s x = some c' →
    c'.regime = .Regime_EL20 := by
  intro x c' hc
  rcases IsaWitness.ModelIface.Arch.L3A.Chain.halves s x with h | h <;> rw [h] at hc <;>
    rw [hc] at b <;> simp only [Option.all_some, Bool.and_eq_true] at b
  · exact isEL20_regime c' b.1
  · exact isEL20_regime c' b.2

set_option maxHeartbeats 1800000 in
/-- Both of `stS`'s configurations are EL2&0. -/
private theorem host_stS :
    ∀ (x : BitVec 64) (c' : Translate.Cfg), Translate.cfgAt stS x = some c' →
    c'.regime = .Regime_EL20 :=
  host_of_halves stS (by decide +kernel)

/-- D2049 joint witness of `IsaWitness.Release.Export.LdpRes.ldp_res_of_prog_ok` at
`IscSealWitness.stS`: the card's `ldp x8, x9, [x0, #8]`, its case program run ok. -/
theorem w_ldp_res_of_prog_ok :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
    (And IsaWitness.ModelIface.Step.S3ExecSet.Facts
    (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts
    (And IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
    (And IsaWitness.ModelIface.Arch.S3Straddle.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts
    (And IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts
    (And IsaWitness.ModelIface.Step.S3Undef.Facts
    (And IsaWitness.ModelIface.Step.StepFacts
    (And IsaWitness.ModelIface.Arch.UserEntryVlow.Facts
    (And IsaWitness.ModelIface.Arch.UserEntryFlags.Facts
    (And IsaWitness.ModelIface.Step.S3DataAbort.Facts
    (And IsaWitness.Std.ArchFacts.CfgAtControlLocal
    (And IsaWitness.Std.Cycle.s4_fetchInstr_stmt
    (Exists fun {canon : IsaWitness.Std.Cycle.InventoryWitnesses} =>
    Exists fun {inv : IsaWitness.Std.Cycle.InventoryWitnesses} =>
    Exists fun {u : IsaWitness.Std.State} => Exists fun {sF : IsaWitness.Std.State} =>
    Exists fun {s0 : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg} =>
    Exists fun {acc : ArmFull.AccessDescriptor} =>
    Exists fun {drawn : ArmFull.__InstrEnc × BitVec 32} => Exists fun {w : BitVec 32} =>
    And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c acc)
    (And (IsaWitness.Std.Cycle.ReachExec u sF s0 drawn w)
    (And (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (And (∀ (x : BitVec 64) (c' : IsaWitness.Std.Translate.Cfg),
      IsaWitness.Std.Translate.cfgAt u x = some c' → c'.regime = ArmFull.Regime.Regime_EL20)
    (Exists fun (real : Type) => Exists fun [Sail.SailReal real] =>
    Exists fun (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) =>
    And (x.Rn.toNat ≠ 31)
    (Exists fun (p : IsaWitness.Std.Prog) =>
    And (∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (CertiFFI.Card.Rules.Release.Export.SvebM1b.ldpProg x)))
    (And (IsaWitness.Std.btiFault { s0 with regs := (ArmFull.Register.SEE.set
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false)
    (And (type_of% IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor)
    (And ((IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x).toNat + 16 ≤ 2 ^ 55)
    (Exists fun {sMid : IsaWitness.Std.State} =>
      p.run s0 = .ok () sMid ∧ ∃ i : Nat, i < 16))))))))))))))))))))))))))))) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  have hCL := C2.cfgAtControlLocal
  have hS4 := S4.s4_fetchInstr
  have hbti := site_bti hS4 Forms.LoadStore.LdpOffset.form.seeIndex H r btype
  obtain ⟨-, -, -, -, hlse⟩ := site_mem Forms.LoadStore.LdpOffset.form.seeIndex H r
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H r readDescDisjoint
    (st := { sX with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sX.regs) })
        rfl rfl
  have hbase : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 ldpX.Rn sX.regs = 0#64 := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [show sX.regs.gpr = stS.regs.gpr from hg]
    have h31 : ¬ ldpX.Rn.toNat = 31 := by decide
    simp only [h31, ite_false]
    decide +kernel
  obtain ⟨st, v, t1, sMid, -, -, -, hok, -⟩ :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.ldp_case_run Rat
    ldpX (by decide) _ ⟨false, rfl⟩ sX hbti hlse
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun _ st _ => st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sX.regs)
    (fun st D hr hm => by
      rw [hbase]
      have rr := ldp_readReady hCL hS4 H r readDescDisjoint hr hm
        (va := (0#64 + Forms.LoadStore.LdpOffset.offset ldpX))
        (fun i hi => by
          rw [va_i]; exact (readByte (8 + i) (by omega)).1 ▸ rfl)
        (fun i hi => by
          rw [va_i]
          exact normalLeaf_site hCL hS4 H r hr hm
            (normalLeaf (8 + i) (by omega)))
        (by decide +kernel) D
      obtain ⟨v, t, hrun, -⟩ := plannedRead_run rr
      exact ⟨v, t, hrun, hr⟩)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, C2.cfgAtControlLocal, S4.s4_fetchInstr, _, _, stS, sF', sX, c, acc, drawn, _,
      H, r, readDescDisjoint, host_stS, Rat, inferInstance, ldpX, by decide, _, ⟨false, rfl⟩,
      hbti,
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor,
      by decide +kernel, sMid, hok, 0, by decide⟩

/-- D2049 joint witness of `TwoRunLdpScope.pairAligned_of_backed` (the aligned pair scope `LdpRes`
uses): the CT0 witness state `LtbCt0Witness.stK true` (data memory backed; its machine scope from
`fetchReady_stK`, its public memory off the secret limbs `secK`, by `machineScope_of_ready`) and
the 8-aligned VA `0`. -/
theorem w_pairAligned_of_backed :
    And IsaWitness.ModelIface.ModelFacts.ForArch
      (Exists fun {s : State} => Exists fun {va : BitVec 64} =>
        And (IsaWitness.Std.Cycle.DataMemoryBacked s)
        (And (∀ (D : ArmFull.AccessDescriptor) (r : ArmFull.Regs),
          IsaWitness.Release.TwoRun.AccRegsOk r →
            CertiFFI.Card.Rules.Release.Export.ReadReadyView.MachineScope s
              (IsaWitness.Std.Mem.accGPR0 ArmFull.MemOp.MemOp_LOAD false false true D r))
        (And (va.toNat % 8 = 0) (va.toNat + 16 ≤ 2 ^ 55)))) :=
  ⟨inferInstance, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true, 0#64,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.dataBacked true,
    fun D r hr => CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope.machineScope_of_ready
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.fetchReady_stK true
        (fun p => ¬ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK p)
        (fun pa h => by simp only [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK]; omega))
      true D r hr,
    by decide, by decide⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2dKit
