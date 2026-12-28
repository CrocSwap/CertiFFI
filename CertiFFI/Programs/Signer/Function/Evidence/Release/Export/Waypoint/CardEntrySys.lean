/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint.CardEntry
public import CertiFFI.Card.Tests.State.W11.Debug
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# `Release.Export.Waypoint.CardEntrySys`: the system side at the recorded card entry

The tables are a tree (`L3A.Tree`): `layout` at every VA (decided at the two VA halves, `treeOk`),
hence `dataBacked` and `readDescDisjoint`; the registers are `IscVarL.stS`'s except the recorded
EL0 ones, so IscVarLSys's register facts re-run verbatim (section `Regs`).
-/

open IsaWitness.Release.Export.Waypoint (mkState_get?)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint.CardEntry
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint
open CertiFFI.Card.Rules.Release.Export.Waypoint
open Sail ArmFull ArmFull.Functions

/-! ## Memory -/

theorem in_ram (x : Nat) : x ∈ ram ↔ x < 0x6000 ∨ (0x20000 ≤ x ∧ x < 0x24000) := by
  simp only [ram, tabEnd, leafEnd, List.mem_append, mem_span]
  omega

theorem mem : memOf stS = b := by
  funext x
  change stS.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  rw [show stS.mem.get? x = _ from mkState_get? _ _ _ _ x]
  split
  · rfl
  · rename_i h
    rw [in_ram] at h
    unfold b tabEnd leafEnd
    rw [if_neg (by omega), if_neg (by omega)]
    rfl

theorem backed (x : Nat) (h : x < 0x6000 ∨ (0x20000 ≤ x ∧ x < 0x24000)) : BackedRam stS x := by
  refine ⟨?_, ?_⟩
  · rw [show stS.mem.get? x = _ from mkState_get? _ _ _ _ x, if_pos ((in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 1 ∨ x >>> 16 = 2 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx | hx <;> rw [hx] <;> decide

/-! ## The tree layout -/

private theorem slot_mem {a : Nat} (h : slot a ≠ 0) : a ∈ slots := by
  unfold slot at h; unfold slots
  repeat' (split at h; · subst_vars; simp)
  exact absurd rfl h

private theorem readDesc_off {ee : Bool} {a : Nat} (h8 : a % 8 = 0) (hl : a + 8 ≤ 0x6000)
    (ha : a ∉ slots) : readDesc b ee a = 0#64 := by
  have hs : slot a = 0 := Classical.byContradiction fun h => ha (slot_mem h)
  have hz : ∀ i < 8, b (a + i) = 0#8 := by
    intro i hi
    unfold b tabEnd tbyte
    rw [if_pos (by omega), show (a + i) / 8 * 8 = a by omega, hs]
    simp
  have h0 : b a = 0#8 := by simpa using hz 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, hz 1 (by decide),
    hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide)]
  cases ee <;> rfl

private def okSlot (c : Cfg) (lvl a : Nat) : Bool :=
  let d := (readDesc b c.ee a).toNat
  if d.testBit 0 then
    if lvl < 3 then d.testBit 1 && tabs.contains (lvl + 1, c.nextTable d)
    else leaves.contains (c.leafBase 3 d) && !d.testBit 52
  else true

private def treeOk (c : Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 &&
    tabs.contains (0, c.tableBase0) &&
    tabs.all (fun p => slots.all (fun a => !(decide (p.2 ≤ a ∧ a < p.2 + 4096)) || okSlot c p.1 a))

theorem tabs_lt : ∀ p ∈ tabs, p.1 ≤ 3 ∧ p.2 % 4096 = 0 ∧ p.2 + 4096 ≤ 0x6000 := by
  intro p hp; simp only [tabs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem leaves_ok : ∀ q ∈ leaves, q % 4096 = 0 ∧ 0x20000 ≤ q ∧ q + 4096 ≤ 0x24000 := by
  intro q hq; simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

private theorem layout_of_ok {c : Cfg} (h : treeOk c = true) : TreeLayoutData c b tabs leaves := by
  simp only [treeOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨g4, ia⟩, root⟩, hall⟩ := h
  have g4 : c.tgx = .TGx_4KB := by revert g4; cases c.tgx <;> simp
  have chk : ∀ p ∈ tabs, ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
      (readDesc b c.ee a).toNat.testBit 0 = true → okSlot c p.1 a = true := by
    intro p hp a h1 h2 h8 hv
    by_cases ha : a ∈ slots
    · rcases hall p hp a ha with hn | ho
      · exact absurd ⟨h1, h2⟩ hn
      · exact ho
    · have := tabs_lt p hp
      rw [readDesc_off h8 (by omega) ha] at hv; simp at hv
  refine ⟨g4, ia, root, fun p hp => ⟨(tabs_lt p hp).1, (tabs_lt p hp).2.1⟩, ?_, ?_,
    fun q hq => (leaves_ok q hq).1⟩
  · intro p hp hl a h1 h2 h8 hv
    have := chk p hp a h1 h2 h8 hv
    simp only [okSlot, hv, hl, ite_true, Bool.and_eq_true, List.contains_iff_mem] at this
    exact this
  · intro p hp hl a h1 h2 h8 hv
    have := chk p hp a h1 h2 h8 hv
    simp only [okSlot, hv, hl, ite_true] at this
    rw [if_neg (by decide)] at this
    simpa only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] using this

set_option maxRecDepth 20000 in
private theorem both :
    (cfgAt stS 0#64).any treeOk = true ∧
    (cfgAt stS 0xFFFF000000000000#64).any treeOk = true := by
  decide +kernel

private theorem half (va : BitVec 64) : (cfgAt stS va).any treeOk = true := by
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves stS va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

/-- **The tables are a tree at every VA.** -/
theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c) :
    TreeLayout c (memOf stS) tabs leaves := by
  have ok := half va
  rw [hc] at ok
  rw [mem]
  exact layout_of_ok ok

theorem total (va : BitVec 64) : (cfgAt stS va).isSome := by
  have h := half va
  cases e : cfgAt stS va <;> simp [e] at h ⊢

set_option maxRecDepth 20000 in
theorem dataBacked : DataMemoryBacked stS := by
  refine dataMemoryBacked_of_tree stS tabs leaves total (fun va c h => .inr (layout va c h))
    (fun p hp => (tabs_lt p hp).2.1) (fun q hq => (leaves_ok q hq).1) ?_ ?_ ?_ ?_ ?_
  · intro p hp i hi; apply backed; have := tabs_lt p hp; omega
  · intro q hq i hi; apply backed; have := leaves_ok q hq; omega
  · intro q hq; have := leaves_ok q hq; omega
  · intro p hp q hq; have := tabs_lt p hp; have := leaves_ok q hq; omega
  · intro k; rfl

theorem readDescDisjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint stS :=
  readDescDisjoint_of_tree stS tabs leaves layout (fun p hp => (tabs_lt p hp).2.1)
    (fun q hq => (leaves_ok q hq).1)
    (fun p hp q hq => by have := tabs_lt p hp; have := leaves_ok q hq; omega)


section Regs
set_option maxRecDepth 20000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem mair : MairEncodingsWellFormed stS.regs := by
  have h : ∀ i : Fin 8, MairByteOk stS.regs
      (IsaWitness.Std.mairByte (if IsaWitness.Std.Leak.WalkRegime.host0R stS.regs then
        Register.MAIR_EL2.get stS.regs else Register.MAIR_EL1.get stS.regs) i.val) := by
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
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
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

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.Waypoint.CardEntry
