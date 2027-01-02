/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformRange
import CertiFFI.Card.Entry.CallSafety.PlatformStart
import CertiFFI.Card.Entry.CallSafety.Static
import CertiFFI.Card.Entry.CallSafety.Access
import IsaWitness.Base.Tools.InputDecide
import IsaWitness.Release.Export.SveV1.Step

/-! The start state of PlatformStart.lean, but with a value of your choice in the thread register TPIDR_EL0: for an example call of a function that uses a variable of the thread.
The proofs are those of PlatformVectorStart.lean and PlatformVectorEntry.lean: no premise of a run looks at this register. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
namespace Tls
def state [d : SynCore.Input] (tls : BitVec 64) (m : Mapping) (entry : BitVec 64) : State :=
  let s := @CertiFFI.Card.Entry.CallSafety.Platform.Linked.state d m entry
  { s with regs := Register.TPIDR_EL0.set tls s.regs }

variable [d : SynCore.Input] (tls : BitVec 64) (m : Mapping) (entry : BitVec 64)

theorem chip : IsaWitness.Release.Export.Assumptions.ChipPremises (state tls m entry) := by
  have chip := SynCore.Placed.chip entry
  exact ⟨chip.aa64el0, chip.noAArch32Above, chip.implementationParameters, chip.securityEncoding,
    ⟨chip.census.debugResources,chip.census.pmuCounters,chip.census.paMax,chip.census.zeroBlock,chip.census.brbeRecords,chip.census.rmeDependencies,
      ⟨chip.census.encoding.res0Walk,chip.census.encoding.mairEncodings,chip.census.encoding.gptConfig,chip.census.encoding.realmEL2⟩⟩, chip.intCfg, chip.nonSecure, chip.gcsEnRes0, chip.ls64Dep, chip.noMteStoreOnly,
    chip.mte4PAuth2, chip.el3SysTrapRes0⟩

theorem sameCfg (v : BitVec 64) : cfgAt (state tls m entry) v = cfgAt (Linked.state m entry) v := by
  refine IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
    (s1 := state tls m entry) (s2 := Linked.state m entry)
    ⟨rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ v
  intro reg hr
  have ne : reg ≠ .TPIDR_EL0 := by intro eq; subst reg; cases hr
  simp [state, Register.TPIDR_EL0, Regs.ref_BitVec_64_set, ne]

theorem software : KernelMaintainedCfg (state tls m entry).regs := by
  have h := SynCore.Placed.software entry
  refine ⟨?_,h.edscrNonDebug,h.mair,h.e0pd1⟩
  unfold Ctx.Holds
  input_decide

theorem off : Debug.Off (state tls m entry) := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (state tls m entry) :=
    ⟨rfl, rfl, (SynCore.Placed.chip entry).noAArch32Above, (SynCore.Placed.chip entry).securityEncoding, (SynCore.Placed.chip entry).aa64el0, (SynCore.Placed.census entry).pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user (SynCore.Placed.chip entry).nonSecure (software tls m entry), rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user (SynCore.Placed.chip entry).nonSecure (software tls m entry)⟩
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

theorem memOk : Mem.Store.MemPremises (state tls m entry) := ⟨rfl, rfl, by input_decide⟩

theorem cfgScope : CfgScope (state tls m entry) := by unfold CfgScope; input_decide

theorem backed (hm : m.checked = true) : DataMemoryBacked (state tls m entry) := by
  have h := Mapping.dataBacked (d := d) hm entry
  constructor
  · simp only [sameCfg]; exact h.cfg
  · simp only [sameCfg]; exact h.walkBacked
  · simp only [sameCfg]; exact h.pageBacked
  · simp only [sameCfg]; exact h.tablesProtected
  · intro k; input_decide

theorem maintained (hm : m.checked = true) : OsMaintainedPremises (state tls m entry) := by
  refine ⟨(software tls m entry), (off tls m entry), ?_, ⟨?_, ?_⟩, ⟨(SynCore.Placed.chip entry).intCfg.1, (SynCore.Placed.chip entry).intCfg.2.2.1, ?_⟩,
    (memOk tls m entry), ?_, rfl, (backed tls m entry hm)⟩
  all_goals first | rfl | input_decide | (unfold PerfUserAccessOff; input_decide)

theorem reset : seeReset (state tls m entry) = state tls m entry := by
  have h : (state tls m entry).regs.bank_Int .SEE = -1 := by input_decide
  have e : Register.SEE.set (-1) (state tls m entry).regs = (state tls m entry).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun (state tls m entry) :=
  ⟨SynCore.el, by input_decide, by input_decide, by input_decide, SynCore.bttNotReset, SynCore.il⟩

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP (state tls m entry) := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP
  input_decide

theorem emu : ModelEmulatorOff (state tls m entry) := by unfold ModelEmulatorOff; input_decide

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false


omit d in
private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false



private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) (state tls m entry) = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) (state tls m entry) = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) (state tls m entry)) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) (state tls m entry) = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) (state tls m entry) = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) (state tls m entry) = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (state tls m entry).regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get (state tls m entry).regs < 0 ∧ featureAt (state tls m entry).regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj tls m entry cc aa ∧ cc.oaBits < 56)
  | _, _ => false

private theorem checkOK : check tls m entry (cfgAt (state tls m entry) 0x48#64) (ifetchAcc (state tls m entry)) = true := by
  rw [sameCfg, Mapping.cfg]
  input_decide

private theorem fetchScope (hm : m.checked = true) {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt (state tls m entry) entry = some c) (h : Conj tls m entry c acc) :
    InScope (state tls m entry) entry acc c := by
  obtain ⟨kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, (SynCore.Placed.chip entry).aa64el0,
    (SynCore.Placed.chip entry).noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    obtain ⟨present, mmio⟩ := Mapping.walkBacked hm (by rw [← sameCfg]; exact hc) ha i hi
    simpa only [state, isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration: in scope at the PC, output size below 56 bits. -/
theorem cfg0 (hm : m.checked = true)
    (half : cfgAt (state tls m entry) entry = cfgAt (state tls m entry) 0x48#64) : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (state tls m entry) = some acc ∧
    Translate.InScope (state tls m entry) (state tls m entry).regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checkOK tls m entry
  cases hc : cfgAt (state tls m entry) 0x48#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc (state tls m entry) <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj tls m entry c acc ∧ c.oaBits < 56 := of_decide_eq_true h
  exact ⟨c, acc, rfl, fetchScope tls m entry hm (half.trans hc) facts.1, facts.2⟩

end Tls

open CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
open S3Rebuild
namespace Tls
variable {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
private theorem atSite (ok : valid m bytes sites ret = true) {i : Nat} (hi : i ∈ sites) :
    (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) ∧
    m.rangeOK i 4 = true ∧ LineCert.WordStatic (wordAt bytes i) := by
  unfold valid at ok
  have h := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,Static.static_of_check h.2⟩

variable [d : SynCore.Input] {tls entry : BitVec 64}

theorem readByte (tls : BitVec 64) (m : Mapping) (entry v : BitVec 64) :
    el0ReadByte? (state tls m entry) v = el0ReadByte? (Linked.state m entry) v := by
  unfold el0ReadByte?
  rw [sameCfg]; rfl

theorem unguarded (tls : BitVec 64) (m : Mapping) (entry v : BitVec 64) :
    el0FetchGuarded? (state tls m entry) v = el0FetchGuarded? (Linked.state m entry) v := by
  unfold el0FetchGuarded?
  rw [sameCfg]; rfl

theorem fetchPA (tls : BitVec 64) (m : Mapping) (entry v : BitVec 64) :
    el0FetchPA? (state tls m entry) v = el0FetchPA? (Linked.state m entry) v := by
  unfold el0FetchPA?
  rw [sameCfg]; rfl

theorem sep (tls : BitVec 64) (m : Mapping) (entry : BitVec 64) (hm : m.checked = true) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (state tls m entry) := by
  simp only [IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint, el0ReadPA?, sameCfg]
  exact Mapping.disjoint hm entry

theorem fetch (_ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {p : BitVec 64} {w : BitVec 32} (site : (imageEnv d.pageByte sites ret).code p w) :
    FetchAt (state tls m entry) p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  obtain ⟨⟨fit,_,al⟩,checked,stat⟩ := atSite ok hi
  refine ⟨?_,stat,fun j => d.pageByte (i+j),?_,rfl⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact al
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    have h := (Mapping.byteOfRange checked j hj).read entry
    rw [readByte, fetchPA]
    refine ⟨h.1,h.2,?_⟩
    intro c hc
    rw [sameCfg] at hc
    exact Mapping.fetchBacked (Mapping.byteOfRange checked j hj).valid entry _ c hc

private theorem quiet (tls : BitVec 64) (m : Mapping) (a : BitVec 64) : QuietPend (state tls m a).regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> input_decide

private theorem noLS (tls : BitVec 64) (m : Mapping) (a : BitVec 64) :
    featureAt (seeReset (state tls m a)).regs .FEAT_LS64 = false := by
  rw [reset]
  input_decide

private theorem scopeAt (low : entry.toNat < 2^55) :
    cfgAt (state tls m entry) entry = cfgAt (state tls m entry) 0x48#64 := by
  apply SvebViewKeep.cfgAt_sameHalf _ _ _
  have h : entry.getLsbD 55 = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow low
  exact h.trans (by decide)

private theorem ready (hm : m.checked = true) (low : entry.toNat < 2^55) {w : BitVec 32}
    (ft : FetchAt (state tls m entry) entry w) : Ready (state tls m entry) entry w := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have atPC := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at atPC
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset (state tls m entry)).regs._PC = entry := by rw [reset] <;> rfl
  have N : NextWordFacts fullInventory (seeReset (state tls m entry)) (img 0) (img 1) (img 2) (img 3) :=
    ⟨by rw [reset]; exact cfg0 tls m entry hm (scopeAt (m := m) low), by rw [p]; exact ft.aligned,
      by rw [p]; exact atPC, cls,l,i,e,k,retry⟩
  refine ⟨rfl,el,quiet tls m entry,by rw [reset]; exact btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,atPC⟩,fun j hj => hi.backed hj,?_⟩
  rw [← eq]
  exact S3RebuildStart.start_of_entry (by rw [reset]; exact chip tls m entry)
    (by rw [reset]; exact maintained tls m entry hm)
    (by rw [reset]; exact entryRun tls m entry)
    (by rw [reset]; exact cfgScope tls m entry)
    (by rw [reset]; exact emu tls m entry)
    (by rw [reset]; exact userP tls m entry)
    N (by simp [noLS]) (fun _ _ hw => hw)

theorem initialAt (ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {i : Nat} (hi : i ∈ sites) :
    At (imageEnv d.pageByte sites ret) (BitVec.ofNat 64 i) (state tls m (BitVec.ofNat 64 i)) := by
  have low : (BitVec.ofNat 64 i).toNat < 2^55 := by
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  have hm := (Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).valid
  have first : (imageEnv d.pageByte sites ret).code (BitVec.ofNat 64 i) (wordAt d.pageByte i) :=
    ⟨i,hi,rfl,rfl⟩
  refine ⟨rfl,_,first,ready hm low (fetch ro ok first),?_,?_,?_,fun _ _ site => fetch ro ok site⟩
  · intro c hc
    rw [reset] at hc
    obtain ⟨_,_,_,scope,small⟩ := cfg0 tls m _ hm (scopeAt (d := d) (m := m) low)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · apply Or.inr
    rw [unguarded]
    exact ((Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).unguarded _)
  · rw [reset]
    exact sep tls m _ hm

theorem readElement (tls : BitVec 64) (m : Mapping) (entry : BitVec 64) (a n : Nat) (x : BitVec (n * 8))
    (_ro : d.writable = false) (ok : m.rangeOK a n = true)
    (eq : ∀ j : Fin n, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state tls m entry) (el0ReadByte? (seeReset (state tls m entry)))
      (BitVec.ofNat 64 a) n x := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [reset, ← BitVec.ofNat_add, readByte, ((Mapping.byteOfRange ok j hj).read entry).1]
    exact congrArg some (eq ⟨j,hj⟩)
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    simp only [IsaWitness.Release.Export.ReadReadyView.NormalLeaf, sameCfg]
    exact (Mapping.byteOfRange ok j hj).normal entry
  · simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [BitVec.toNat_ofNat]
    omega

theorem readWord (tls : BitVec 64) (m : Mapping) (entry : BitVec 64) (a : Nat) (x : BitVec 64)
    (ro : d.writable = false) (ok : m.rangeOK a 8 = true)
    (eq : ∀ j : Fin 8, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state tls m entry) (el0ReadByte? (seeReset (state tls m entry)))
      (BitVec.ofNat 64 a) 8 x :=
  readElement tls m entry a 8 x ro ok eq

open CertiFFI.Card.Walk.CalleeFrame
theorem store {p : BitVec 64} {n : Nat} (h : StoreAccess (Linked.state m entry) p n) :
    StoreAccess (state tls m entry) p n := by
  refine ⟨?_, ?_, h.low⟩
  · simp only [reset, IsaWitness.Release.Export.KitMem.WriteNoAlias, el0ReadPA?, sameCfg]
    have a := h.alias
    rw [Mapping.reset] at a
    exact a
  · intro j hj
    rw [reset, el0Write?, sameCfg]
    have wr := h.wr j hj
    rw [Mapping.reset] at wr
    exact wr

theorem budget {E : Env} {p : BitVec 64} {n : Nat} (h : ByteBudget E (Linked.state m entry) p n) :
    ByteBudget E (state tls m entry) p n := by
  refine ⟨⟨h.alignBot, h.alignBits, ?_, fun i hi => store (h.w16 i hi), h.low, h.inW⟩,
    fun j hj => store (h.byte j hj)⟩
  intro i hi
  simp only [reset, IsaWitness.Release.Export.ReadReadyView.NormalLeaf, sameCfg]
  have a := h.normal i hi
  rw [Mapping.reset] at a
  exact a

/-- What may be written in the start state of PlatformStart.lean may be written here. -/
theorem writeGrant {E : Env} {p : BitVec 64} {n : Nat} (h : Access.WriteGrant E (Linked.state m entry) p n) : Access.WriteGrant E (state tls m entry) p n := by
  refine ⟨⟨h.low, fun j hj => ?_⟩, fun j hj => store (h.byte j hj), h.inW⟩
  simp only [reset, IsaWitness.Release.Export.ReadReadyView.NormalLeaf, sameCfg]
  have a := h.normal j hj
  rw [Mapping.reset] at a
  exact a
/-- The thread register holds the chosen value. -/
theorem thread (tls : BitVec 64) (m : Mapping) (entry : BitVec 64) : ArmFull.Register.TPIDR_EL0.get (state tls m entry).regs = tls := by
  simp [state, Register.TPIDR_EL0, Regs.ref_BitVec_64_set]
end Tls
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
