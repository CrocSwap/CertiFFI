/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Tests.State.SynLdpA
public import CertiFFI.Card.Tests.State.W11.Debug
import IsaWitness.Release.Export.SveV1.Step
/-!
# [X] The system side of the post-seal example entry state `stS` (A5/W6, export, part 2)

W11's chip, kernel-maintained, debug-off and memory-backing proofs, re-run at `stS`
(`Release.Export.SynLdpA`): the table pages are W11's (`byteC_tables`), and `stS`'s registers
differ from W11's only in PC and SSBS, so each register-only fact is re-decided on `stS.regs`.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.ChipPremises
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynLdpA
open CertiFFI.Card.Tests.State
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stS x :=
  backed_F ⟨x, h⟩

private theorem byteC_tables (x : Nat) (h : x < 0x20000) : byteC x = CertiFFI.Card.Tests.State.W11.byte x :=
  byteC_tables_F ⟨x, h⟩

end CertiFFI.Card.Rules.Release.Export.SynLdpA

namespace CertiFFI.Card.Rules.Release.Export.SynLdpA
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
/-! ## W3: the system side at `stS` (W11's proofs over `byteC` and `stS.regs`) -/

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
    (cfgAt stS 0#64).any works = true ∧
    (cfgAt stS 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt stS va).any works = true := by
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves stS va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

private theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c) :
    ChainLayout c (memOf stS) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 := by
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

theorem noWrite (va : BitVec 64) : el0WritePA? stS va = none := by
  refine IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.readOnly layout ?_ va
  intro v c h
  have ok := half v
  rw [h] at ok
  rw [mem]
  change (c.el0Perms {} (readDesc byteC c.ee 0x3000).toNat).w = false
  simpa only [Bool.not_eq_true'] using
    (Bool.and_eq_true_iff.mp (show works c = true from ok)).2

theorem total (va : BitVec 64) : (cfgAt stS va).isSome := by
  have h := half va
  cases e : cfgAt stS va <;> simp [e] at h ⊢

set_option maxRecDepth 20000 in
theorem dataBacked : DataMemoryBacked stS := by
  refine dataMemoryBacked_of_chain stS CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_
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

theorem mair : MairEncodingsWellFormed stS.regs := by
  have h : ∀ i : Fin 8, MairByteOk stS.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stS.regs) i.val) ∧
      MairByteOk stS.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stS.regs) i.val) ∧
      MairByteOk stS.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stS.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stS.regs := by
  have h : DebugResourcesWellFormed stS.regs ∧ PmuCountersWellFormed stS.regs ∧
      PAMaxWellFormed stS.regs ∧ ZeroBlockWellFormed stS.regs ∧ BrbeRecordsWellFormed stS.regs ∧
      RmeDependencies stS.regs ∧ Res0WalkWellFormed stS.regs ∧ GptConfigWellFormed stS.regs ∧
      RealmEL2 stS.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stS := by
  have h : ImplementationParametersWellFormed stS.regs ∧ SecurityEncodingValid stS.regs ∧
    CycleInterruptEntryConfig stS.regs ∧ NonSecureCycle stS.regs ∧
    ( featureAt stS.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stS.regs) = 0#1) ∧
    ( featureAt stS.regs .FEAT_LS64_V = true ∨ featureAt stS.regs .FEAT_LS64_ACCDATA = true →
    featureAt stS.regs .FEAT_LS64 = true) ∧
    ( featureAt stS.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stS.regs .FEAT_MTE4 = true → featureAt stS.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stS.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stS.regs) = 0#1) ∧
    (featureAt stS.regs .FEAT_S1PIE = false → featureAt stS.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stS.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig Regime.noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stS.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stS.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem off : Debug.Off stS := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx stS :=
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

theorem memOk : Mem.Store.MemPremises stS := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stS := by unfold CfgScope; decide +kernel

theorem maintained : OsMaintainedPremises stS := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs

section ClosedForms
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

/-- Closed form of `layout` (C17, hypothesis-free); its precondition is inhabited:
`layout_F_nonempty`. -/
theorem layout_F (p : {q : BitVec 64 × Cfg // cfgAt stS q.1 = some q.2}) :
    ChainLayout p.1.2 (memOf stS) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 :=
  @layout p.1.1 p.1.2 p.2

theorem layout_F_nonempty : Nonempty {q : BitVec 64 × Cfg // cfgAt stS q.1 = some q.2} :=
  by obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (total 0#64); exact ⟨⟨(0#64, c), hc⟩⟩

end ClosedForms

end CertiFFI.Card.Rules.Release.Export.SynLdpA
