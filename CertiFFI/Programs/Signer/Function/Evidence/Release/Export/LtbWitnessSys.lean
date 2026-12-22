/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
public import CertiFFI.Card.Tests.State.W11.Debug
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The system side of the lessThanBit entry state `stC` (A5, export, part 2)

W11's chip, kernel-maintained, debug-off and memory-backing proofs, re-run at `stC`
(`Release.Export.LtbWitness`): the table pages are W11's (`byteC_tables`), and `stC`'s registers
differ from W11's only in PC and SSBS, so each register-only fact is re-decided on `stC.regs`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
/-! ## W3: the system side at `stC` (W11's proofs over `byteC` and `stC.regs`) -/

private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0).toNat.testBit 0 && (readDesc m c.ee 0).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0).toNat == 0x1000 &&
  (readDesc m c.ee 0x1000).toNat.testBit 0 && (readDesc m c.ee 0x1000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1000).toNat == 0x2000 &&
  (readDesc m c.ee 0x2000).toNat.testBit 0 && (readDesc m c.ee 0x2000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x2000).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3000).toNat == 0x20000 &&
    !(readDesc m c.ee 0x3000).toNat.testBit 52

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

private def works (c : Cfg) : Bool :=
  chainOk byteC c && !(c.el0Perms {} (readDesc byteC c.ee 0x3000).toNat).w

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem both :
    (cfgAt stC 0#64).any works = true ∧
    (cfgAt stC 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt stC va).any works = true := by
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves stC va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stC va = some c) :
    ChainLayout c (memOf stC) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 := by
  have ok := half va
  rw [hc] at ok
  have hc := (Bool.and_eq_true_iff.mp (show works c = true from ok)).1
  rw [mem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [CertiFFI.Card.Tests.State.W11.tbM]; omega
  · intro l hl; simp only [CertiFFI.Card.Tests.State.W11.tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byteC c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      rw [byteC_tables _ (by unfold CertiFFI.Card.Tests.State.W11.tbM at *; omega)]
      unfold CertiFFI.Card.Tests.State.W11.byte
      rw [ite_eq_right (by unfold CertiFFI.Card.Tests.State.W11.tbM at *; omega)]
      rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩

theorem noWrite (va : BitVec 64) : el0WritePA? stC va = none := by
  refine IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.readOnly layout ?_ va
  intro v c h
  have ok := half v
  rw [h] at ok
  rw [mem]
  change (c.el0Perms {} (readDesc byteC c.ee 0x3000).toNat).w = false
  simpa only [Bool.not_eq_true'] using
    (Bool.and_eq_true_iff.mp (show works c = true from ok)).2

theorem total (va : BitVec 64) : (cfgAt stC va).isSome := by
  have h := half va
  cases e : cfgAt stC va <;> simp [e] at h ⊢

set_option maxRecDepth 20000 in
theorem dataBacked : DataMemoryBacked stC := by
  refine dataMemoryBacked_of_chain stC CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_
    (by decide) ?_ ?_
  · exact total
  · exact fun va c h => .inr (layout va c h)
  · intro l hl; unfold CertiFFI.Card.Tests.State.W11.tbM; omega
  · intro l hl i hi; apply backed; unfold CertiFFI.Card.Tests.State.W11.tbM; omega
  · intro i hi; apply backed; omega
  · intro l hl; unfold CertiFFI.Card.Tests.State.W11.tbM; omega
  · intro k; rfl

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem mair : MairEncodingsWellFormed stC.regs := by
  have h : ∀ i : Fin 8, MairByteOk stC.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stC.regs) i.val) ∧
      MairByteOk stC.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stC.regs) i.val) ∧
      MairByteOk stC.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stC.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stC.regs := by
  have h : DebugResourcesWellFormed stC.regs ∧ PmuCountersWellFormed stC.regs ∧
      PAMaxWellFormed stC.regs ∧ ZeroBlockWellFormed stC.regs ∧ BrbeRecordsWellFormed stC.regs ∧
      RmeDependencies stC.regs ∧ Res0WalkWellFormed stC.regs ∧ GptConfigWellFormed stC.regs ∧
      RealmEL2 stC.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stC := by
  have h : ImplementationParametersWellFormed stC.regs ∧ SecurityEncodingValid stC.regs ∧
    CycleInterruptEntryConfig stC.regs ∧ NonSecureCycle stC.regs ∧
    ( featureAt stC.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stC.regs) = 0#1) ∧
    ( featureAt stC.regs .FEAT_LS64_V = true ∨ featureAt stC.regs .FEAT_LS64_ACCDATA = true →
    featureAt stC.regs .FEAT_LS64 = true) ∧
    ( featureAt stC.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stC.regs .FEAT_MTE4 = true → featureAt stC.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stC.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stC.regs) = 0#1) ∧
    (featureAt stC.regs .FEAT_S1PIE = false → featureAt stC.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stC.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stC.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stC.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem off : Debug.Off stC := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx stC :=
    ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user chip.nonSecure software, rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user chip.nonSecure software⟩
  · decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
  · decide +kernel

theorem memOk : Mem.Store.MemPremises stC := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stC := by unfold CfgScope; decide +kernel

theorem maintained : OsMaintainedPremises stC := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
