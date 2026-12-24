/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.SynCoreSysDefs
public import CertiFFI.Card.Execution.Assumptions.Premises
import IsaWitness.Base.Tools.InputDecide
import IsaWitness.Release.Export.WalkCongr
import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Tests.State.SynCore
public import CertiFFI.Card.Tests.State.W11.Debug
import IsaWitness.Release.Export.SveV1.Step
/-!
# System premises for single-transfer witnesses

Walk congruence reduces both virtual-address halves to a fixed register configuration.
Only the descriptor checks distinguish the two page permissions.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.ChipPremises
open CertiFFI.Card.Rules.Release.Export.SynCore.Input
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Tests.State
variable [d : Input]
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stS x :=
  backed_F ⟨x, h⟩

private theorem byteC_tables (x : Nat) (h : x < 0x20000) (h0 : x ≠ 0x3000) : byteC x = CertiFFI.Card.Tests.State.W11.byte x :=
  byteC_tables_F ⟨x, ⟨h, h0⟩⟩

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

omit d in
private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

omit d in
/-- The translation controls do not contain `BTYPE`. -/
private theorem cfg_btype (s : State) (b : BitVec 2) (va : BitVec 64) :
    cfgAt { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with BTYPE := b } } } va =
      cfgAt s va := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
  refine CertiFFI.Card.Bridge.ModelIface.Step.Export.C2.cfgAtControlLocal s _ va fun l hl => ?_
  have free : (IsaWitness.Std.ArchFacts.translationControlLocs.all fun l =>
      !(Loc.pstate .BTYPE).overlaps l) = true := by decide +kernel
  have apart : (Loc.pstate .BTYPE).overlaps l = false := by
    simpa using List.all_eq_true.1 free l hl
  exact IsaWitness.Std.Loc.copy_frame (.pstate .BTYPE) l apart
    { s.regs with PSTATE := { s.regs.PSTATE with BTYPE := b } } s.regs l (List.mem_singleton.2 rfl)

set_option maxRecDepth 20000 in
theorem cfgBase (va : BitVec 64) : cfgAt stS va = cfgAt base va :=
  (cfg_btype stS 0#2 va).symm.trans
    (IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
      (s1 := { stS with regs := { stS.regs with PSTATE := { stS.regs.PSTATE with BTYPE := 0#2 } } })
      (s2 := base)
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
       fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ va)

private def works (c : Cfg) : Bool :=
  chainOk byteC c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem both :
    (cfgAt stS 0#64).any works = true ∧
    (cfgAt stS 0xFFFF000000000000#64).any works = true := by
  rw [cfgBase, cfgBase]
  cases d with | mk _ _ _ w _ => cases w <;> input_decide

private theorem half (va : BitVec 64) : (cfgAt stS va).any works = true := by
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves stS va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

private theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c) :
    ChainLayout c (memOf stS) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 := by
  have ok := half va
  rw [hc] at ok
  have hc : chainOk byteC c = true := ok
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
      rw [byteC_tables _ (by unfold CertiFFI.Card.Tests.State.W11.tbM at *; omega) (by unfold CertiFFI.Card.Tests.State.W11.tbM at *; omega)]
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

theorem total (va : BitVec 64) : (cfgAt stS va).isSome := by
  have h := half va
  cases e : cfgAt stS va <;> simp [e] at h ⊢

/- The caller may choose any entry PC on the initialized code page.
Only the PC changes. The table walk and physical memory are identical. -/
namespace Placed

abbrev state (entry : BitVec 64) : State := { stS with regs := { stS.regs with _PC := entry } }

theorem origin : state 0x48#64 = stS := by
  rw [← pc (d := d)]

variable (entry : BitVec 64)

/-- Prove the frame on a symbolic state before applying it to the initialized RAM. -/
theorem memOf_state : memOf (state entry) = memOf stS :=
  (fun s : State => show memOf { s with regs := { s.regs with _PC := entry } } = memOf s from rfl) stS

theorem backed_state (x : Nat) : BackedRam (state entry) x ↔ BackedRam stS x :=
  (fun s : State => show BackedRam { s with regs := { s.regs with _PC := entry } } x ↔
    BackedRam s x from Iff.rfl) stS

set_option maxRecDepth 20000 in
theorem cfgAt_state (va : BitVec 64) : cfgAt (state entry) va = cfgAt stS va :=
  IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
    (s1 := state entry) (s2 := stS)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ va

set_option maxRecDepth 20000 in
theorem dataBacked : DataMemoryBacked (state entry) := by
  refine dataMemoryBacked_of_chain (state entry) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_
    (by decide) ?_ ?_
  · intro va; rw [cfgAt_state]; exact total va
  · intro va c h
    rw [cfgAt_state] at h
    rw [memOf_state]
    exact .inr (layout va c h)
  · intro l hl; unfold CertiFFI.Card.Tests.State.W11.tbM; omega
  · intro l hl i hi; rw [backed_state]; apply backed; unfold CertiFFI.Card.Tests.State.W11.tbM; omega
  · intro i hi; rw [backed_state]; apply backed; omega
  · intro l hl; unfold CertiFFI.Card.Tests.State.W11.tbM; omega
  · intro k; input_decide

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem mair : MairEncodingsWellFormed (state entry).regs := by
  have h : ∀ i : Fin 8, MairByteOk (state entry).regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      (state entry).regs) i.val) ∧
      MairByteOk (state entry).regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get (state entry).regs) i.val) ∧
      MairByteOk (state entry).regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get (state entry).regs) i.val) := by
    unfold MairByteOk
    input_decide
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady (state entry).regs := by
  have h : DebugResourcesWellFormed (state entry).regs ∧ PmuCountersWellFormed (state entry).regs ∧
      PAMaxWellFormed (state entry).regs ∧ ZeroBlockWellFormed (state entry).regs ∧ BrbeRecordsWellFormed (state entry).regs ∧
      RmeDependencies (state entry).regs ∧ Res0WalkWellFormed (state entry).regs ∧ GptConfigWellFormed (state entry).regs ∧
      RealmEL2 (state entry).regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    input_decide
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,(mair entry),i,j⟩

theorem chip : ChipPremises (state entry) := by
  have h : ImplementationParametersWellFormed (state entry).regs ∧ SecurityEncodingValid (state entry).regs ∧
    CycleInterruptEntryConfig (state entry).regs ∧ NonSecureCycle (state entry).regs ∧
    ( featureAt (state entry).regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get (state entry).regs) = 0#1) ∧
    ( featureAt (state entry).regs .FEAT_LS64_V = true ∨ featureAt (state entry).regs .FEAT_LS64_ACCDATA = true →
    featureAt (state entry).regs .FEAT_LS64 = true) ∧
    ( featureAt (state entry).regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt (state entry).regs .FEAT_MTE4 = true → featureAt (state entry).regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt (state entry).regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get (state entry).regs) = 0#1) ∧
    (featureAt (state entry).regs .FEAT_S1PIE = false → featureAt (state entry).regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get (state entry).regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig Regime.noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    input_decide
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, (census entry), interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg (state entry).regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds (state entry).regs = true := by input_decide
  refine ⟨atoms, .inr ?_, (mair entry), ?_⟩
  · input_decide
  · unfold EL0E0pd1 EL0E0pd1Of; input_decide

theorem off : Debug.Off (state entry) := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (state entry) :=
    ⟨rfl, rfl, (chip entry).noAArch32Above, (chip entry).securityEncoding, (chip entry).aa64el0, (census entry).pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user (chip entry).nonSecure (software entry), rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user (chip entry).nonSecure (software entry)⟩
  · input_decide
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1 <;> input_decide
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1 <;> input_decide
  · input_decide

theorem memOk : Mem.Store.MemPremises (state entry) := ⟨rfl, rfl, by input_decide⟩

theorem cfgScope : CfgScope (state entry) := by unfold CfgScope; input_decide

theorem maintained : OsMaintainedPremises (state entry) := by
  refine ⟨(software entry), (off entry), ?_, ⟨?_, ?_⟩, ⟨(chip entry).intCfg.1, (chip entry).intCfg.2.2.1, ?_⟩,
    (memOk entry), ?_, rfl, (dataBacked entry)⟩
  all_goals first | rfl | input_decide | (unfold PerfUserAccessOff; input_decide)

end Regs
end Placed

section Regs
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem dataBacked : DataMemoryBacked stS := by
  rw [← Placed.origin]
  exact Placed.dataBacked _
theorem mair : MairEncodingsWellFormed stS.regs := by
  rw [← Placed.origin]
  exact Placed.mair _
theorem census : CensusReady stS.regs := by
  rw [← Placed.origin]
  exact Placed.census _
theorem chip : ChipPremises stS := by
  rw [← Placed.origin]
  exact Placed.chip _
theorem software : KernelMaintainedCfg stS.regs := by
  rw [← Placed.origin]
  exact Placed.software _
theorem off : Debug.Off stS := by
  rw [← Placed.origin]
  exact Placed.off _
theorem memOk : Mem.Store.MemPremises stS := by
  rw [← Placed.origin]
  exact Placed.memOk _
theorem cfgScope : CfgScope stS := by
  rw [← Placed.origin]
  exact Placed.cfgScope _
theorem maintained : OsMaintainedPremises stS := by
  rw [← Placed.origin]
  exact Placed.maintained _

end Regs

section ClosedForms
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

/-- Closed form of `layout` (C17, hypothesis-free); its precondition is inhabited:
`layout_F_nonempty`. -/
theorem layout_F (p : {q : BitVec 64 × Cfg // cfgAt stS q.1 = some q.2}) :
    ChainLayout p.1.2 (memOf stS) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 :=
  @layout d p.1.1 p.1.2 p.2

theorem layout_F_nonempty : Nonempty {q : BitVec 64 × Cfg // cfgAt stS q.1 = some q.2} :=
  by obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (total 0#64); exact ⟨⟨(0#64, c), hc⟩⟩

end ClosedForms

end CertiFFI.Card.Rules.Release.Export.SynCore
