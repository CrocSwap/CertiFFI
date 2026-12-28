/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.SealTest.Function.W1SealDefs
public import CertiFFI.Card.Tests.State.W11.Ram
public import CertiFFI.Card.Tests.State.W11.Debug
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness
public import CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
public import CertiFFI.Card.Rules.Release.Export.CardProgress
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSvc
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSyncEnd
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.ReceiptTransport
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Interrupt.FetchAt
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# IsaWitness.Release.Export.W1Seal (state, Start, first SVC cycle)

The seal witness's first state (contract W1, surge): `stP` is W11's witness (`W11.st`) with a
code page holding the seal prefix `SVC #0; MOVZ X0, #4; MOVZ X1, #0; SVC #0` at VA 0, PC 0, and
the first call's arguments: `X8 = 167` (`prctl`), `X0 = 38` (`PR_SET_NO_NEW_PRIVS`), `X1 = 1`.
The table pages are W11's, so W11's chip, kernel-maintained, debug-off and memory-backing
proofs are re-run here as `LtbSealWitnessSys` re-runs them at `stS`: each register fact is
decided on `stP.regs` and each memory fact uses `byteP_tables`.
-/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3Rebuild.NextWordFacts (h357 hal hcfg hcls hcode hesb himp hldxp hretry)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.SealTest.Function.W1Seal
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteP j)) m).get? x =
      if x ∈ l then some (byteP x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stP.mem.get? x = if x ∈ W11.ram then some (byteP x) else none := by
  unfold stP
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem mem : memOf stP = byteP := by
  funext x
  change stP.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [W11.in_ram] at h
    change 0#8 = byteP x
    have h32 : ¬ x / 4096 = 32 := by omega
    simp only [byteP, h32, ite_false]
    unfold W11.byte W11.word
    split
    · repeat' first | split | omega | simp
    · rfl

private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stP x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((W11.in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The table pages are W11's: below the code page the two memories agree. -/
private theorem byteP_tables (x : Nat) (h : x < 0x20000) : byteP x = W11.byte x := by
  have h32 : ¬ x / 4096 = 32 := by omega
  simp only [byteP, h32, ite_false]

theorem pc : stP.regs._PC = 0#64 := by decide +kernel
theorem el : stP.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem il : stP.regs.PSTATE.IL = 0#1 := by decide +kernel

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
  chainOk byteP c && !(c.el0Perms {} (readDesc byteP c.ee 0x3000).toNat).w

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem both :
    (cfgAt stP 0#64).any works = true ∧
    (cfgAt stP 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt stP va).any works = true := by
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves stP va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

private theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stP va = some c) :
    ChainLayout c (memOf stP) W11.tbM W11.tbM 0x20000 := by
  have ok := half va
  rw [hc] at ok
  have hc := (Bool.and_eq_true_iff.mp (show works c = true from ok)).1
  rw [mem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [W11.tbM]; omega
  · intro l hl; simp only [W11.tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byteP c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      rw [byteP_tables _ (by unfold W11.tbM at *; omega)]
      unfold W11.byte
      rw [ite_eq_right (by unfold W11.tbM at *; omega)]
      rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩

theorem noWrite (va : BitVec 64) : el0WritePA? stP va = none := by
  refine IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.readOnly layout ?_ va
  intro v c h
  have ok := half v
  rw [h] at ok
  rw [mem]
  change (c.el0Perms {} (readDesc byteP c.ee 0x3000).toNat).w = false
  simpa only [Bool.not_eq_true'] using
    (Bool.and_eq_true_iff.mp (show works c = true from ok)).2

theorem total (va : BitVec 64) : (cfgAt stP va).isSome := by
  have h := half va
  cases e : cfgAt stP va <;> simp [e] at h ⊢

set_option maxRecDepth 20000 in
theorem dataBacked : DataMemoryBacked stP := by
  refine dataMemoryBacked_of_chain stP W11.tbM W11.tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_
    (by decide) ?_ ?_
  · exact total
  · exact fun va c h => .inr (layout va c h)
  · intro l hl; unfold W11.tbM; omega
  · intro l hl i hi; apply backed; unfold W11.tbM; omega
  · intro i hi; apply backed; omega
  · intro l hl; unfold W11.tbM; omega
  · intro k; rfl

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem mair : MairEncodingsWellFormed stP.regs := by
  have h : ∀ i : Fin 8, MairByteOk stP.regs
      (IsaWitness.Std.mairByte (if IsaWitness.Std.Leak.WalkRegime.host0R stP.regs then
        Register.MAIR_EL2.get stP.regs else Register.MAIR_EL1.get stP.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stP.regs := by
  have h : DebugResourcesWellFormed stP.regs ∧ PmuCountersWellFormed stP.regs ∧
      PAMaxWellFormed stP.regs ∧ ZeroBlockWellFormed stP.regs ∧ BrbeRecordsWellFormed stP.regs ∧
      RmeDependencies stP.regs ∧ Res0WalkWellFormed stP.regs ∧ GptConfigWellFormed stP.regs ∧
      RealmEL2 stP.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stP := by
  have h : ImplementationParametersWellFormed stP.regs ∧ SecurityEncodingValid stP.regs ∧
    CycleInterruptEntryConfig stP.regs ∧ NonSecureCycle stP.regs ∧
    ( featureAt stP.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stP.regs) = 0#1) ∧
    ( featureAt stP.regs .FEAT_LS64_V = true ∨ featureAt stP.regs .FEAT_LS64_ACCDATA = true →
    featureAt stP.regs .FEAT_LS64 = true) ∧
    ( featureAt stP.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stP.regs .FEAT_MTE4 = true → featureAt stP.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stP.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stP.regs) = 0#1) ∧
    (featureAt stP.regs .FEAT_S1PIE = false → featureAt stP.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stP.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stP.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stP.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem off : Debug.Off stP := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx stP :=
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

theorem memOk : Mem.Store.MemPremises stP := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stP := by unfold CfgScope; decide +kernel

theorem maintained : OsMaintainedPremises stP := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs

end CertiFFI.Programs.SealTest.Function.W1Seal

/-!
# IsaWitness.Release.Export.W1SealStart

The first cycle's `Start` at the seal state `stP` (contract W1, surge): the entry facts
(`LtbSealWitnessRStart`'s proofs re-run at `stP`, PC 0, code page PA `0x20000`), the code bytes
of the seal prefix decided per byte (as `S3RebuildStartW11`), and `start_of_entry` for the word
`SVC #0` (`codeW 0`).
-/

namespace CertiFFI.Programs.SealTest.Function.W1Seal
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open Sail ArmFull ArmFull.Functions

section B
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Cycle.Proof

/-- The check over the seal prefix's 16 bytes (one configuration: the lower half's). -/
theorem chkAll : (List.range 16).all (fun i => chk i (cfgAt stP 0#64)) = true := by
  decide +kernel

theorem chkAll0 : chk 0 (cfgAt stP 0#64) = true :=
  List.all_eq_true.mp chkAll 0 (List.mem_range.mpr (by decide))

private theorem cfgAt_low (i : Nat) (hi : i < 16) :
    cfgAt stP (BitVec.ofNat 64 i) = cfgAt stP 0#64 :=
  CertiFFI.Card.Rules.Release.Export.SvebViewKeep.cfgAt_sameHalf stP _ _ (by
    simp only [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])

/-- **The seal prefix's EL0 view at `stP`.** VA `i < 16` reads the code page's byte `i` and is
fetchable. -/
private theorem readByte (i : Nat) (hi : i < 16) :
    el0ReadByte? stP (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? stP (BitVec.ofNat 64 i)).isSome := by
  have hc : chk i (cfgAt stP (BitVec.ofNat 64 i)) = true := by
    rw [cfgAt_low i hi]
    exact List.all_eq_true.mp chkAll i (List.mem_range.mpr hi)
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stP (BitVec.ofNat 64 i) with _ | cc
  · rw [h] at hc; cases hc
  rw [h] at hc
  simp only [chk, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hf⟩, -⟩ := hc
  rw [mem]
  rcases hR : okResult (translate cc byteP ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rcases hF : okResult (translate cc byteP ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pf, uf⟩
  · rw [hF] at hf; cases hf
  have hb := backed (0x20000 + i) (.inr ⟨by omega, by omega⟩)
  have hpg : byteP (0x20000 + i) = pageByte i := by
    have h32 : (0x20000 + i) / 4096 = 32 := by omega
    have hmod : (0x20000 + i) % 4096 = i := by omega
    simp only [byteP, h32, hmod, ite_true]
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, hR, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, lookup]
    simp only [(W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte, hpg]
  · simp [hF]

/-- `stP` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stP : seeReset stP = stP := by
  have h : stP.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) stP.regs = stP.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem bttB : (match stP.regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset stP.regs := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun stP :=
  ⟨el, by decide +kernel, by decide +kernel, by decide +kernel, bttNotReset, il⟩

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP stP := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP; decide +kernel

theorem emu : ModelEmulatorOff stP := by unfold ModelEmulatorOff; decide +kernel

private theorem regimeB : (match runVal (TranslationRegime EL0) stP with
    | some .Regime_EL20 => true | _ => false) = true := by decide +kernel

theorem regime : runVal (TranslationRegime EL0) stP = some .Regime_EL20 := by
  have h := regimeB
  cases hr : runVal (TranslationRegime EL0) stP with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases r <;> first | rfl | cases h
theorem tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stP.regs) = 1#1 := by decide +kernel
theorem irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get stP.regs) = 0#1 := by decide +kernel

private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20000
    | _ => false

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ((translate cc byteP (accessOf aa true) 0#64).alts.all goodAlt = true) ∧
  ((translate cc byteP (accessOf aa true) 0#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) stP = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) stP = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) stP) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) stP = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) stP = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) stP = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stP.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get stP.regs < 0 ∧ featureAt stP.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt stP 0#64) (ifetchAcc stP) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP 0#64 = some c) (h : Conj c acc) :
    InScope stP 0#64 acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, chip.aa64el0,
    chip.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout _ c hc) _ _ a ha
    unfold W11.tbM at bound
    obtain ⟨present, mmio⟩ := backed (a + i) (by omega)
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration: in scope at the PC, output size below 56 bits. -/
theorem cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stP = some acc ∧
    Translate.InScope stP stP.regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked
  cases hc : cfgAt stP 0#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc stP <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj c acc := of_decide_eq_true h
  have h0 : chk 0 (cfgAt stP 0#64) = true := chkAll0
  rw [hc] at h0
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h0
  exact ⟨c, acc, rfl, by rw [pc]; exact fetchScope hc facts, h0.2⟩

theorem code_stP : CodeAtPC stP stP.regs._PC (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) := by
  have b0 := readByte 0 (by omega)
  have b1 := readByte 1 (by omega)
  have b2 := readByte 2 (by omega)
  have b3 := readByte 3 (by omega)
  unfold CodeAtPC
  rw [pc, show (0#64 + 1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (0#64 + 2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (0#64 + 3 : BitVec 64) = BitVec.ofNat 64 3 from rfl]
  exact ⟨by rw [b0.1], by rw [b1.1], by rw [b2.1], by rw [b3.1],
    b0.2, b1.2, b2.2, b3.2⟩

theorem svc_word : codeWord (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) = (codeW 0) := by decide

end B

section S
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk

/-- The `SVC #0` word's per-word facts at `stP`. -/
theorem next_svc : NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory stP
    (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) where
  hcfg := cfg0
  hal := by rw [pc]; decide
  hcode := code_stP
  hcls := by
    rw [svc_word]
    exact ⟨.svc_aarch64_instrs_system_exceptions_runtime_svc, by decide +kernel,
      by decide +kernel⟩
  hldxp := by rw [svc_word]; decide +kernel
  himp := by rw [svc_word]; decide +kernel
  hesb := by rw [svc_word]; decide +kernel
  h357 := by
    rw [svc_word]
    exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
  hretry := by
    rw [svc_word]; intro f0 f h0 hab
    have cl : classifyForm (codeW 0) =
        some .svc_aarch64_instrs_system_exceptions_runtime_svc := by
      decide +kernel
    rw [cl] at h0; cases h0
    have above : (match classifyFormAbove
        Form.svc_aarch64_instrs_system_exceptions_runtime_svc.seeIndex
        (codeW 0) with
      | some g => (IsaWitness.Release.Export.FormInventory.fullInventory g).isSome
      | none => true) = true := by decide +kernel
    rw [hab] at above; exact above

/-- **The first seal cycle's `Start`** at `stP` (word `SVC #0`). -/
theorem start_stP (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.FormInventory.fullInventory stP c acc
        (codeWord (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3)) sF :=
  start_of_entry (s := stP) (by rw [seeReset_stP]; exact chip)
    (by rw [seeReset_stP]; exact maintained) (by rw [seeReset_stP]; exact entryRun)
    (by rw [seeReset_stP]; exact cfgScope) (by rw [seeReset_stP]; exact emu)
    (by rw [seeReset_stP]; exact userP) (by rw [seeReset_stP]; exact next_svc)
    (fun h => by rw [seeReset_stP] at h; exact absurd h (by decide +kernel)) (fun _ _ h => h)

end S

end CertiFFI.Programs.SealTest.Function.W1Seal

/-!
# IsaWitness.Release.Export.W1SealCycle

The seal witness's first cycle (contract W1, D2049): IsaWitness's `SvcCycle.svcCycle_af` instantiated
at the seal's first state `stP` (`W1State`), so its hypotheses are jointly satisfiable at a real
state. From `stP` (`SVC #0` at PC 0) the Sail cycle runs and ends in an SVC exception entry
(`ESR.EC = 0x15`) to EL1/EL2, with `stP`'s EL0 configuration at every VA, its memory, and its
projected registers with the PC advanced by 4.

The hypotheses come from `W1Start.start_stP` (the S3 hypotheses, `CfgScope`, the run scope), the
SVC word (`observedView` with the quiet interrupt poll `quiet_cycleTakePending` and the code
bytes `code_stP`), and facts decided on `stP`: `BTYPE = 0`, `E2H = TGE = 1`, the EL20 regime, and a
fetch walk at PC 0 with no access-flag/dirty update. Instances: the closed `SveV1Closed` ones.

LABEL: `stP` is a concrete SYNTHETIC seal prefix (`SVC #0; MOVZ X0, #4; MOVZ X1, #0; SVC #0` on
W11's tables at VA 0), not the deployed `v1_seal` sequence at image addresses. This is joint
satisfiability of `svcCycle`'s hypotheses (D2049), not a trace of the deployed binary. Only the
fetch walk without an access-flag update is exercised (`noUpd` holds at `stP`).
-/
namespace CertiFFI.Programs.SealTest.Function.W1Seal
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

theorem btype0 : stP.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem svcHost : IsaWitness.Std.Release.SvcHost stP := ⟨by decide +kernel, tge⟩

private def noUpdChk : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa =>
    (Translate.translate cc byteP (Translate.accessOf aa true) 0#64).alts.all (·.update.isNone)
  | _, _ => false

set_option maxHeartbeats 4000000 in
private theorem noUpdChecked : noUpdChk (cfgAt stP 0#64) (ifetchAcc stP) = true := by
  decide +kernel

/-- The fetch walk at `stP`'s PC performs no access-flag/dirty update. -/
private theorem noUpd {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP stP.regs._PC = some c)
    (ha : ifetchAcc stP = some acc) :
    ∀ alt ∈ (Translate.translate c (Translate.memOf stP) (Translate.accessOf acc true)
      stP.regs._PC).alts, alt.update = none := by
  have h := noUpdChecked
  rw [pc] at hc ⊢
  rw [hc, ha] at h
  rw [mem]
  intro alt hm
  simp only [noUpdChk, List.all_eq_true] at h
  exact Option.isNone_iff_eq_none.mp (h alt hm)

theorem quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend stP.regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> decide +kernel

theorem user : Debug.UserCtx stP :=
  ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩

/-- The first cycle at `stP` fetches `SVC #0`. -/
private theorem svcWord {c : Translate.Cfg} {acc : AccessDescriptor}
    (FH : IsaWitness.Std.SveV1.FetchHyp stP c acc) :
    IsaWitness.Std.Release.Boundary.cycleSvcWord stP = some (codeW 0) := by
  have noNmi : featureAt stP.regs .FEAT_NMI = false := by decide +kernel
  obtain ⟨req, s1, draw, poll, _⟩ :=
    IsaWitness.Release.Export.CardProgress.quiet_cycleTakePending user noNmi quiet
  have installed := IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code_stP
  rw [svc_word] at installed
  have aligned : stP.regs._PC.toNat % 4 = 0 := by rw [pc]; rfl
  have obs := (IsaWitness.Std.SveV1.observedView FH draw poll aligned).mpr installed
  unfold IsaWitness.Std.Release.Boundary.cycleSvcWord
  rw [obs]
  rfl

section Cycle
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
/-- The closed `S3V2Top.Facts` at `fullInventory` (`SveV1Closed.s3V2Top_Facts`, `canon_eq_full`). -/
local instance s3V2Facts_full :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory := by
  rw [← IsaWitness.Release.Export.SvebM1b.canon_eq_full IsaWitness.Release.Export.SveV1Closed.I0 rfl]
  exact IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts

/-- **W1, D2049**: `svcCycle` at the seal's first state `stP`: the `SVC #0` cycle runs and ends in
an SVC exception entry (EC `0x15`) to EL1/EL2 with `stP`'s EL0 configuration and memory, and
`stP`'s projected registers with the PC advanced by 4.

Scope (reviewer-2, D2169): the memory conclusion is `svcCycle`'s, i.e. the `noUpd` case, where
`stP`'s code leaf already has `AF = 1` and the fetch writes no descriptor. A consumer that needs
memory equality across the SVC in general must use `svcCycle_af` at an `AF = 0` variant of `stP`
(follow-up W1-AF, owner surge, after launch-1's `SvcCycleAF` is repinned). -/
theorem svcCycle_stP (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ v, (__TopLevel (real := real) () : SailM Unit) stP = .ok () v ∧
      (v.regs.PSTATE.EL = EL1 ∨ v.regs.PSTATE.EL = EL2) ∧
      ((IsaWitness.Std.Release.Boundary.entryEsr v).toNat >>> 26) % 64 = 21 ∧
      (projRegs v).pc - 4#64 = (projRegs stP).pc ∧
      (∀ va, Translate.cfgAt v va = Translate.cfgAt stP va) ∧ v.mem = stP.mem := by
  obtain ⟨c, acc, sF, B⟩ := start_stP real
  have H := B.H
  have hcs := B.hcs
  have hRS := B.hRS
  rw [seeReset_stP] at H hcs hRS
  have FH : IsaWitness.Std.SveV1.FetchHyp stP c acc :=
    ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal, H.syncCfg,
      H.nonSecure, H.hdataBacked⟩
  have hIn : Translate.InScope stP stP.regs._PC acc c := by cases H.tr <;> assumption
  obtain ⟨v, cycle, level, _, _, ec, pc, cfg, alt, member, memory⟩ :=
    IsaWitness.Release.Export.SvcCycle.svcCycle_af (real := real)
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr H hcs hRS svcHost
      (by rw [svcWord FH]; exact Option.some_ne_none _) btype0 regime
  refine ⟨v, cycle, level, ec, pc, cfg, ?_⟩
  rw [memory, noUpd hIn.cfg H.hacc alt member]
  rfl

end Cycle

end CertiFFI.Programs.SealTest.Function.W1Seal
