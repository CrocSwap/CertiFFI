/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
import CertiFFI.Card.Bridge.Cycle.Gb10Memory
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformAlignment
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserFetchDraw
import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
import CertiFFI.Card.Rules.Release.TwoRun.SecKeep

/-! D2934: Joint witness skeleton (non-vacuity) for the CT secp256k1 signing kernel card.
Inhabits `CtSignX L a img F₀ sk msg nd r k s ∧ OnCore s ∧ EntryY.AccessOK (ctFullScope L a) k s`
directly on a concrete GB10-shaped state derived from `Seal.ArchWitness.stateOf .ctKernel`
(patching only `SP_EL0` and `gpr[0..4]` to point to mapped, disjoint low-half regions).
Zero `sorry`, zero axioms; no execution is claimed here (proofs attach in Phase 2e). -/
open IsaWitness.Release.Export.Bridge.Cycle (FetchBackedScope)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.Assumptions.ChipPremises (aa64el0 census el3SysTrapRes0 gcsEnRes0 implementationParameters intCfg ls64Dep mte4PAuth2 noAArch32Above noMteStoreOnly nonSecure securityEncoding)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Deploy.MemLink
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Standard.V1Cfg (gb10IdView)
open OSWitness.Chip (idViewOf)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Bridge.Cycle
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.OS.Standard
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime (LaunchRecord SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Patch only `SP_EL0` and `gpr` in a state, preserving memory and all system/PSTATE/ID/PC
registers. -/
def patchGprSp (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31) : State :=
  { s with regs := { s.regs with SP_EL0 := sp, gpr := g } }

private theorem patchGprSp_agree_rebuild (s : State) (sp : BitVec 64)
    (g : Vector (BitVec 64) 31) :
    Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs (patchGprSp s sp g).regs := by
  have hok : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs,
      (match l with
        | .gpr _ | .field .SP_EL0 | .z _ | .vlow _ | .p _ => false
        | _ => true) = true := by
    decide +kernel
  intro l hl
  have h := hok l hl
  cases l with
  | gpr _ | z _ | vlow _ | p _ => contradiction
  | field f =>
    cases f <;> first | contradiction | rfl
  | nzcv => rfl
  | pstate f =>
    cases f <;> rfl
  | bBitVec_32 k | bVector_BitVec_32_16 k | bVector_BitVec_32_4 k | bVector_BitVec_64_32 k
  | bBitVec_64 k | bVector_BitVec_64_16 k | bVector_BitVec_64_4 k | bVector_BitVec_32_31 k
  | bBool k | bInt k | bBitVec_1 k | bBitVec_56 k | bBitVec_16 k | bBitVec_4 k
  | bBitVec_128 k | bVector_Bool_32 k | bVector_BitVec_64_64 k | bOption_InterruptID k
  | bBitVec_8 k | bBitVec_2 k | bVector_BitVec_64_7 k | bSignal k =>
    dsimp [Loc.copy, patchGprSp]; simp [LocAlg.regmap_set_self]

private theorem patchGprSp_cfgAt (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    Translate.cfgAt (patchGprSp s sp g) va = Translate.cfgAt s va :=
  IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (patchGprSp_agree_rebuild s sp g) va

private theorem patchGprSp_el0ReadPA? (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    Translate.el0ReadPA? (patchGprSp s sp g) va = Translate.el0ReadPA? s va := by
  unfold Translate.el0ReadPA?
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_el0ReadByte? (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    Translate.el0ReadByte? (patchGprSp s sp g) va = Translate.el0ReadByte? s va := by
  unfold Translate.el0ReadByte?
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_el0FetchPA? (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    Translate.el0FetchPA? (patchGprSp s sp g) va = Translate.el0FetchPA? s va := by
  unfold Translate.el0FetchPA?
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_el0Write? (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    Translate.el0Write? (patchGprSp s sp g) va = Translate.el0Write? s va := by
  unfold Translate.el0Write?
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_el0WritePA? (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    IsaWitness.Std.Leak.el0WritePA? (patchGprSp s sp g) va =
      IsaWitness.Std.Leak.el0WritePA? s va := by
  unfold IsaWitness.Std.Leak.el0WritePA?
  rw [patchGprSp_el0Write?]

private theorem patchGprSp_userMem (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    userMem (patchGprSp s sp g) va = userMem s va := by
  unfold userMem
  exact patchGprSp_el0ReadByte? s sp g va

private theorem patchGprSp_readTranslation (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    IsaWitness.Std.UserTranslation.readTranslation (patchGprSp s sp g) va =
      IsaWitness.Std.UserTranslation.readTranslation s va := by
  unfold IsaWitness.Std.UserTranslation.readTranslation
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_fetchTranslation (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    IsaWitness.Std.UserTranslation.fetchTranslation (patchGprSp s sp g) va =
      IsaWitness.Std.UserTranslation.fetchTranslation s va := by
  unfold IsaWitness.Std.UserTranslation.fetchTranslation
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_userMap (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    userMap (patchGprSp s sp g) va = userMap s va := by
  unfold userMap
  simp only [readTranslation, fetchTranslation, patchGprSp_readTranslation,
    patchGprSp_fetchTranslation, patchGprSp_el0ReadPA?, patchGprSp_el0Write?,
    patchGprSp_el0FetchPA?]

private theorem patchGprSp_translated (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) (p : Nat) :
    EntryY.translated (patchGprSp s sp g) va p ↔ EntryY.translated s va p := by
  unfold EntryY.translated
  rw [patchGprSp_el0ReadPA?, patchGprSp_el0WritePA?, patchGprSp_el0FetchPA?]

private theorem patchGprSp_normalLeaf (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (va : BitVec 64) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (patchGprSp s sp g) va ↔
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf s va := by
  unfold IsaWitness.Release.Export.ReadReadyView.NormalLeaf
  rw [patchGprSp_cfgAt]
  rfl

private theorem patchGprSp_rdd {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (patchGprSp s sp g) := by
  intro x y c pa hc hr a ha i hi
  rw [patchGprSp_cfgAt] at hc
  rw [patchGprSp_el0ReadPA?] at hr
  exact h x y c pa hc hr a ha i hi

private theorem patchGprSp_dataBacked {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : DataMemoryBacked s)
    (hlit : ∀ k : AccessType,
      Translate.runVal (ArmFull.Functions.BigEndian k) (patchGprSp s sp g) = some false) :
    DataMemoryBacked (patchGprSp s sp g) where
  cfg va := by rw [patchGprSp_cfgAt]; exact h.cfg va
  walkBacked va c hc a hf d hd i hi := by
    rw [patchGprSp_cfgAt] at hc; exact h.walkBacked va c hc a hf d hd i hi
  pageBacked va c hc a hf alt halt pa attrs nG gp hok := by
    rw [patchGprSp_cfgAt] at hc; exact h.pageBacked va c hc a hf alt halt pa attrs nG gp hok
  tablesProtected va c hc a hf hw alt halt pa attrs nG gp hok va' c' hc' a' d hd := by
    rw [patchGprSp_cfgAt] at hc hc'
    exact h.tablesProtected va c hc a hf hw alt halt pa attrs nG gp hok va' c' hc' a' d hd
  littleEndian := hlit

private theorem patchGprSp_spaceContent (k : LinuxK) (s : State) (sp : BitVec 64)
    (g : Vector (BitVec 64) 31) :
    space.content k (userSide (patchGprSp s sp g)) = space.content k (userSide s) := by
  funext v
  unfold AddrSpaceSpec.content userSide
  dsimp
  rw [patchGprSp_userMem]

private theorem patchGprSp_accessOK {F : VA → Prop} {k : LinuxK} {s : State}
    {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : EntryY.AccessOK F k s) : EntryY.AccessOK F k (patchGprSp s sp g) where
  read v p hv hr := by
    rw [patchGprSp_el0ReadPA?] at hr
    rw [patchGprSp_userMem]
    exact h.read v p hv hr
  fetch v p hv hf := by
    rw [patchGprSp_el0FetchPA?] at hf
    exact h.fetch v p hv hf
  write v p hv hw := by
    rw [patchGprSp_el0WritePA?] at hw
    exact h.write v p hv hw
  ram v p hv ht := by
    rw [patchGprSp_translated] at ht
    have ⟨hbr, hlb, hm⟩ := h.ram v p hv ht
    refine ⟨hbr, ?_, ?_⟩
    · unfold EntryY.logicalByte at hlb ⊢
      rw [patchGprSp_spaceContent]
      exact hlb
    · rw [patchGprSp_userMap]; exact hm
  aliases v w p hvw hw hlow ht := by
    rw [patchGprSp_el0WritePA?] at hw
    rw [patchGprSp_translated] at ht
    exact h.aliases v w p hvw hw hlow ht
  tags v w p q hv htag ht1 ht2 := by
    rw [patchGprSp_translated] at ht1 ht2
    exact h.tags v w p q hv htag ht1 ht2
  tables v p hlow ht y c hc a d hd i hi := by
    rw [patchGprSp_translated] at ht
    rw [patchGprSp_cfgAt] at hc
    exact h.tables v p hlow ht y c hc a d hd i hi

private theorem patchGprSp_census {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : CensusReady s.regs) : CensusReady (patchGprSp s sp g).regs :=
  ⟨h.debugResources, h.pmuCounters, h.paMax, h.zeroBlock, h.brbeRecords, h.rmeDependencies,
   ⟨h.encoding.res0Walk, h.encoding.mairEncodings, h.encoding.gptConfig, h.encoding.realmEL2⟩⟩

private theorem patchGprSp_chip {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : ChipPremises s) : ChipPremises (patchGprSp s sp g) where
  aa64el0 := h.aa64el0
  noAArch32Above := h.noAArch32Above
  implementationParameters := h.implementationParameters
  securityEncoding := h.securityEncoding
  census := patchGprSp_census h.census
  intCfg := h.intCfg
  nonSecure := h.nonSecure
  gcsEnRes0 := h.gcsEnRes0
  ls64Dep := h.ls64Dep
  noMteStoreOnly := h.noMteStoreOnly
  mte4PAuth2 := h.mte4PAuth2
  el3SysTrapRes0 := h.el3SysTrapRes0

private theorem patchGprSp_run {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : IsaWitness.Release.Export.S3RebuildStart.EntryRun s) : IsaWitness.Release.Export.S3RebuildStart.EntryRun (patchGprSp s sp g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem patchGprSp_emu {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : ModelEmulatorOff s) : ModelEmulatorOff (patchGprSp s sp g) := by
  unfold ModelEmulatorOff at h ⊢; exact h

private theorem patchGprSp_user {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : IsaWitness.Release.Export.CycleKeepsUserOk.userP s) : IsaWitness.Release.Export.CycleKeepsUserOk.userP (patchGprSp s sp g) := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP at h ⊢; exact h

private theorem patchGprSp_pending {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (patchGprSp s sp g).regs := by
  unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend at h ⊢; exact h

private theorem patchGprSp_software {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : KernelMaintainedCfg s.regs) : KernelMaintainedCfg (patchGprSp s sp g).regs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2, h3, h4⟩
  intro a ha
  have ha1 := h1 a ha
  cases a <;> exact ha1

/-- Concrete base state at `ct_ecdsa_sign_envelope` (`stateOf .ctKernel`). -/
abbrev cs : State := stateOf .ctKernel

private theorem ctMem {v : VA} (h : mapped v) : userMem cs v = some (virtualByte v) :=
  (readbackOf (bt := .ctKernel) v h).1

private theorem ctEnv : Environment record (SignerFootprint record) kernel cs := by
  have proc := joint.2.1
  have zeros : ∀ i : Fin 8, let v := Runtime.Seal.Evidence.ProcessChecks.base + 8 + BitVec.ofNat 64 i.val;
      (pageClass (page v)).isSome = true ∧ virtualByte v = 0 := by decide +kernel
  have four : ∀ i : Fin 4, let v := Runtime.Seal.Evidence.ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
      (pageClass (page v)).isSome = true ∧ virtualByte v = 0 := by decide +kernel
  have flags : readLE (userMem cs) (record.rseqArea + 16) 4 = some 0 := by
    apply Runtime.Seal.Evidence.ProcessChecks.zeroRead
    intro i hi
    exact (ctMem (four ⟨i,hi⟩).1).trans (congrArg some (four ⟨i,hi⟩).2)
  have pending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend cs.regs := by
    unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend; decide +kernel
  exact ⟨rfl,pending,proc.policy.1,proc.policy.2.2.2.1,proc.filter,
    proc.mode.1,quietAt (fun i hi => (ctMem (zeros ⟨i,hi⟩).1).trans (congrArg some (zeros ⟨i,hi⟩).2)),
    isolated,proc.registered,flags,proc.tagged⟩

/-- Linked CT text runs through the end of ct_rfc6979_next. -/
def witnessTextLen : Nat := Facts.ct.textEnd - Facts.ct.envelope

/-- The constant range includes the generator table and SHA256_K. -/
def witnessRodataLen : Nat := Facts.ct.constantsEnd - Facts.ct.gTable

/-- Linked layout derived from the pinned image's generated symbol facts. -/
def witnessLayout : CtKernelLayout where
  textBase   := pointer Facts.ct.envelope
  textLen    := witnessTextLen
  rodataBase := pointer Facts.ct.gTable
  rodataLen  := witnessRodataLen
  envOff     := 0
  innerOff   := Facts.ct.inner - Facts.ct.envelope
  gTableOff  := 0
  sha256KOff := Facts.ct.sha256K - Facts.ct.gTable
  gTable_in  := by decide +kernel
  sha256K_in := by decide +kernel
  env_in      := by decide +kernel
  inner_in    := by decide +kernel
  text_align  := by unfold pointer; decide +kernel
  env_align   := by decide +kernel
  inner_align := by decide +kernel

/-- Concrete caller arguments placed inside mapped RW regions (`0x70000000` stack, `0x20000000`
`sig65`, `0x20010000` `sk`, `0x20020000` `msg`, `hasNdata = 0`). -/
def witnessArgs : CtSignArgs where
  sig65     := 0x20000000#64
  sk        := 0x20010000#64
  msg       := 0x20020000#64
  ndata     := 0#64
  hasNdata  := 0#32
  sp0       := 0x7000f000#64
  ret       := entry
  sp_align  := by decide
  sp_room   := by decide
  ret_align := by decide +kernel
  ret_low   := by decide +kernel

/-- Concrete GPR file matching `witnessArgs` at `ct_ecdsa_sign_envelope` entry. -/
def witnessX (i : Fin 31) : VA :=
  match i.val with
  | 0 => witnessArgs.sig65
  | 1 => witnessArgs.sk
  | 2 => witnessArgs.msg
  | 3 => witnessArgs.ndata
  | 4 => 0#64
  | _ => initialX i

/-- Concrete register file: identical to `initial .ctKernel ∅` on every system, PSTATE, ID,
and PC register, changing only `SP_EL0` and `gpr[0..4]`. -/
def witnessRegs : ArmFull.Regs :=
  { (initial .ctKernel ∅).regs with
    SP_EL0 := witnessArgs.sp0
    gpr := Vector.ofFn witnessX }

/-- Concrete entry state: `patchGprSp cs witnessArgs.sp0 (Vector.ofFn witnessX)`. -/
def witnessState : State :=
  patchGprSp cs witnessArgs.sp0 (Vector.ofFn witnessX)

private abbrev witnessEmpty : State :=
  { initial .ctKernel ∅ with regs := witnessRegs }

/-- Concrete byte image read directly from `virtualByte` over `witnessLayout`. -/
def witnessImage : CtKernelImage where
  codeByte   := fun i => virtualByte (witnessLayout.textBase + BitVec.ofNat 64 i)
  rodataByte := fun i => virtualByte (witnessLayout.rodataBase + BitVec.ofNat 64 i)

/-- Concrete 32-byte array built from a byte reader. -/
def mkBytes32 (f : Nat → BitVec 8) : Bytes 32 :=
  ⟨ByteArray.mk (Array.ofFn fun i : Fin 32 => UInt8.ofNat (f i.val).toNat),
   by simp [ByteArray.size]⟩

def witnessSk : Bytes 32 :=
  mkBytes32 fun i => virtualByte (witnessArgs.sk + BitVec.ofNat 64 i)

def witnessMsg : Bytes 32 :=
  mkBytes32 fun i => virtualByte (witnessArgs.msg + BitVec.ofNat 64 i)

private theorem mkBytes32_get (f : Nat → BitVec 8) (i : Fin 32) :
    BitVec.ofNat 8 ((mkBytes32 f).val.get! i.val).toNat = f i.val := by
  have hget : ((mkBytes32 f).val.get! i.val) = UInt8.ofNat (f i.val).toNat := by
    simp [mkBytes32, ByteArray.get!, i.isLt]
  rw [hget]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem witness_reset : seeReset witnessState = witnessState := by
  have h : witnessState.regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) witnessState.regs = witnessState.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem witness_hostVhe :
    IsaWitness.Std.SimdAccess.hostAt (seeReset witnessState).regs = true := by
  rw [witness_reset]
  have h1 : featureAt witnessRegs .FEAT_VHE = true := by decide +kernel
  have h2 : IsaWitness.Std.SimdAccess.el2At witnessRegs = true := by
    unfold IsaWitness.Std.SimdAccess.el2At; decide +kernel
  have h3 : IsaWitness.Std.SimdAccess.hostBits witnessRegs = true := by
    unfold IsaWitness.Std.SimdAccess.hostBits; decide +kernel
  change (featureAt witnessRegs .FEAT_VHE && IsaWitness.Std.SimdAccess.el2At witnessRegs &&
    IsaWitness.Std.SimdAccess.hostBits witnessRegs) = true
  rw [h1, h2, h3]
  rfl

private theorem witness_e0eZero :
    _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset witnessState).regs) = 0#1 := by
  rw [witness_reset]
  change _get_SCTLRType_E0E (Register.SCTLR_EL2.get witnessRegs) = 0#1
  decide +kernel

private theorem witness_idView :
    idViewOf (seeReset witnessState) =
      gb10IdView (featureAt (seeReset witnessState).regs) := by
  rw [witness_reset]
  have c : witnessRegs.bank_BitVec_64 .CTR_EL0 = OSWitness.Generated.el0.ctr := by decide +kernel
  have d : witnessRegs.bank_BitVec_64 .DCZID_EL0 = OSWitness.Generated.el0.dczid := by decide +kernel
  have f : witnessRegs.bank_BitVec_64 .CNTFRQ_EL0 = OSWitness.Generated.el0.cntfrq := by decide +kernel
  unfold idViewOf gb10IdView
  change ({ ctr := witnessRegs.bank_BitVec_64 .CTR_EL0,
            dczid := witnessRegs.bank_BitVec_64 .DCZID_EL0,
            cntfrq := witnessRegs.bank_BitVec_64 .CNTFRQ_EL0,
            features := featureAt witnessRegs } : OSWitness.Chip.IdView) =
         ({ ctr := OSWitness.Generated.el0.ctr,
            dczid := OSWitness.Generated.el0.dczid,
            cntfrq := OSWitness.Generated.el0.cntfrq,
            features := featureAt witnessRegs } : OSWitness.Chip.IdView)
  rw [c, d, f]

private theorem witness_cfgUpper :
    (Translate.cfgAt (seeReset witnessState) (1#64 <<< 55)).isSome := by
  rw [witness_reset, witnessState, patchGprSp_cfgAt]
  exact (maintained (bt := .ctKernel) (memoryOf .ctKernel) dataBacked).dataBacked.cfg (1#64 <<< 55)

private theorem witness_disjoint : CtSignDisjoint witnessLayout witnessArgs := by
  have htext : witnessLayout.textBase.toNat = bias + Facts.ct.envelope := by
    unfold witnessLayout pointer; decide +kernel
  have hro : witnessLayout.rodataBase.toNat = bias + Facts.ct.gTable := by
    unfold witnessLayout pointer; decide +kernel
  have hsp : (witnessArgs.sp0 - 4128#64).toNat = 0x7000dfe0 := by decide
  have hlt : bias + Facts.ct.gTable + witnessRodataLen < bias + Facts.ct.envelope := by decide +kernel
  have htxHi : bias + Facts.ct.envelope + witnessTextLen < 0x20000000 := by decide +kernel
  have hret : witnessArgs.ret.toNat = bias + Facts.postSealRootOff := by
    unfold witnessArgs Runtime.Seal.ArchWitness.entry pointer; decide +kernel
  have hretOut : bias + Facts.postSealRootOff < bias + Facts.ct.envelope ∨
      bias + Facts.ct.envelope + witnessTextLen ≤ bias + Facts.postSealRootOff := by decide +kernel
  have htLen : witnessLayout.textLen = witnessTextLen := rfl
  have hrLen : witnessLayout.rodataLen = witnessRodataLen := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro va ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [hsp] at this; change _ = (0x20000000 + j % 2^64) % 2^64 at this; omega
  · rintro va ⟨i, hi, rfl⟩ (⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨hne, _⟩)
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      rw [hsp] at this; change _ = (0x20010000 + j % 2^64) % 2^64 at this; omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      rw [hsp] at this; change _ = (0x20020000 + j % 2^64) % 2^64 at this; omega
    · exact hne rfl
  · rintro va ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    rw [hrLen] at hj
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [hsp, hro] at this; omega
  · rintro va ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    rw [htLen] at hj
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [hsp, htext] at this; omega
  · rintro va ⟨i, hi, rfl⟩ (⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨hne, _⟩)
    · have := congrArg BitVec.toNat h
      simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    · have := congrArg BitVec.toNat h
      simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    · exact hne rfl
  · rintro va ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    rw [hrLen] at hj
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [hro] at this; change (0x20000000 + i % 2^64) % 2^64 = _ at this; omega
  · rintro va ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    rw [htLen] at hj
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [htext] at this; change (0x20000000 + i % 2^64) % 2^64 = _ at this; omega
  · rintro ⟨i, hi, h⟩
    rw [htLen] at hi
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [hret, htext] at this; omega
  · rintro va (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨hne, _⟩) | ⟨i, hi, rfl⟩)
    · rw [htLen] at hi; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [htext]; omega
    · rw [hrLen] at hi; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hro]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hsp]; omega
    · simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · exact (hne rfl).elim
    · simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem witness_code_mapped {va : BitVec 64} (h : ctCodeScope witnessLayout va) :
    pageClass (page va) = some (false, true) := by
  obtain ⟨i, hi, rfl⟩ := h
  have htext : witnessLayout.textBase.toNat = bias + Facts.ct.envelope := by
    unfold witnessLayout pointer; decide +kernel
  have hi' : i < witnessTextLen := hi
  have hlo : bias + Facts.load1Vaddr ≤ bias + Facts.ct.envelope := by decide +kernel
  have hhi : bias + Facts.ct.envelope + witnessTextLen ≤ bias + Facts.load1Vaddr + Facts.load1Memsz := by
    decide +kernel
  have hlt : bias + Facts.ct.envelope + witnessTextLen < 2 ^ 64 := by decide +kernel
  apply pageCheck_sound textCheck <;>
    (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [htext]; omega)

private theorem witness_rodata_mapped {va : BitVec 64} (h : ctRodataScope witnessLayout va) :
    (pageClass (page va)).isSome = true := by
  obtain ⟨i, hi, rfl⟩ := h
  have hro : witnessLayout.rodataBase.toNat = bias + Facts.ct.gTable := by
    unfold witnessLayout pointer; decide +kernel
  have hi' : i < witnessRodataLen := hi
  have hlo : bias + Facts.load0Vaddr ≤ bias + Facts.ct.gTable := by decide +kernel
  have hhi : bias + Facts.ct.gTable + witnessRodataLen ≤ bias + Facts.load0Vaddr + Facts.load0Memsz := by
    decide +kernel
  have hlt : bias + Facts.ct.gTable + witnessRodataLen < 2 ^ 64 := by decide +kernel
  exact mapped_of_page (pageCheck_sound roCheck
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hro]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hro]; omega))

theorem witness_stack_rw {va : BitVec 64} (h : ctEnvStack witnessArgs va) :
    pageClass (page va) = some (true, false) := by
  obtain ⟨i, hi, rfl⟩ := h
  have hsp : (witnessArgs.sp0 - 4128#64).toNat = 0x7000dfe0 := by decide
  have hlo : 0x70000000 ≤ page ((witnessArgs.sp0 - 4128#64) + BitVec.ofNat 64 i) := by
    unfold page; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hsp]; omega
  have hhi : page ((witnessArgs.sp0 - 4128#64) + BitVec.ofNat 64 i) < 0x70010000 := by
    unfold page; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hsp]; omega
  have hpage : ∀ k : Fin 16, pageClass (0x70000000 + k.val * 4096) = some (true, false) := by
    decide +kernel
  have hk : (page ((witnessArgs.sp0 - 4128#64) + BitVec.ofNat 64 i) - 0x70000000) / 4096 < 16 := by
    omega
  have heq : page ((witnessArgs.sp0 - 4128#64) + BitVec.ofNat 64 i) =
      0x70000000 + ((page ((witnessArgs.sp0 - 4128#64) + BitVec.ofNat 64 i) - 0x70000000) / 4096) * 4096 := by
    unfold page at *; omega
  rw [heq]
  exact hpage ⟨_, hk⟩

theorem witness_out_rw {va : BitVec 64} (h : ctOutScope witnessArgs va) :
    pageClass (page va) = some (true, false) := by
  obtain ⟨i, hi, rfl⟩ := h
  have hp : page (witnessArgs.sig65 + BitVec.ofNat 64 i) = 0x20000000 := by
    unfold page witnessArgs
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hp]
  decide +kernel

theorem witness_in_mapped {va : BitVec 64} (h : ctInScope witnessArgs va) :
    (pageClass (page va)).isSome = true := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨hne, _⟩
  · have hp : page (witnessArgs.sk + BitVec.ofNat 64 i) = 0x20010000 := by
      unfold page witnessArgs; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hp]; decide +kernel
  · have hp : page (witnessArgs.msg + BitVec.ofNat 64 i) = 0x20020000 := by
      unfold page witnessArgs; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hp]; decide +kernel
  · exact (hne rfl).elim

theorem witness_data_mapped {va : BitVec 64} (h : ctDataScope witnessLayout witnessArgs va) :
    mapped va := by
  rcases h with h | h | h | h
  · exact witness_rodata_mapped h
  · unfold mapped; rw [witness_stack_rw h]; rfl
  · exact witness_in_mapped h
  · unfold mapped; rw [witness_out_rw h]; rfl

private theorem witness_scope_sub_foot {va : BitVec 64}
    (h : ctFullScope witnessLayout witnessArgs va) :
    SignerFootprint record va := by
  obtain ⟨w, hw, tag⟩ := h
  have hsp : (witnessArgs.sp0 - 4128#64).toNat = 0x7000dfe0 := by decide
  have hwLow : w.toNat < 0x50000840 ∨ (0x60010000 ≤ w.toNat ∧ w.toNat < 2 ^ 55) := by
    have htext : witnessLayout.textBase.toNat = bias + Facts.ct.envelope := by
      unfold witnessLayout pointer; decide +kernel
    have hro : witnessLayout.rodataBase.toNat = bias + Facts.ct.gTable := by
      unfold witnessLayout pointer; decide +kernel
    have htxHi : bias + Facts.ct.envelope + witnessTextLen < 0x20000000 := by decide +kernel
    have hroHi : bias + Facts.ct.gTable + witnessRodataLen < 0x20000000 := by decide +kernel
    have htLen : witnessLayout.textLen = witnessTextLen := rfl
    have hrLen : witnessLayout.rodataLen = witnessRodataLen := rfl
    rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
      (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨hne, _⟩) | ⟨i, hi, rfl⟩
    · rw [htLen] at hi; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [htext]; omega
    · rw [hrLen] at hi; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hro]; omega
    · right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hsp]; omega
    · left; simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · left; simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · exact (hne rfl).elim
    · left; simp only [witnessArgs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hmod : va.toNat % 2 ^ 56 = w.toNat := by
    have ht : va.toNat % 2 ^ 56 = w.toNat % 2 ^ 56 := by
      have h1 : (va &&& 0x00ffffffffffffff#64).toNat = (w &&& 0x00ffffffffffffff#64).toNat :=
        congrArg BitVec.toNat tag
      simpa only [BitVec.toNat_and, BitVec.toNat_ofNat,
        show 0x00ffffffffffffff % 2 ^ 64 = 2 ^ 56 - 1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod] using h1
    have hlt : w.toNat < 2 ^ 56 := by omega
    rw [Nat.mod_eq_of_lt hlt] at ht
    exact ht
  refine ⟨?_, ?_, ?_⟩
  · rw [← BitVec.testBit_toNat]
    have hbit : va.toNat.testBit 55 = (va.toNat % 2 ^ 56).testBit 55 := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [hbit, hmod]
    exact Nat.testBit_lt_two_pow (by omega)
  · rintro ⟨v0, t0, j, hj, rfl⟩
    have small : vvarLen ≤ 0x10000 := by decide
    change (0x60000000#64 + BitVec.ofNat 64 j).toNat % 2 ^ 56 = va.toNat % 2 ^ 56 at t0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at t0
    omega
  · rintro ⟨v0, t0, b, hmem, j, hj, rfl⟩
    change b ∈ (linuxRseq 0x50000840#64).kernelFields at hmem
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> dsimp at hj <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at t0 <;> omega

private theorem witness_env :
    Environment record (ctFullScope witnessLayout witnessArgs) kernel witnessState := by
  have he := ctEnv
  have hpending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend witnessState.regs :=
    patchGprSp_pending he.pending
  have heqMem : userMem witnessState = userMem cs :=
    funext (patchGprSp_userMem cs _ _)
  have hflags : readLE (userMem witnessState) (record.rseqArea + 16) 4 = some 0 := by
    rw [heqMem]
    exact he.flags
  have hquiet : LinuxQuiet (record.tidOf record.main) (ctFullScope witnessLayout witnessArgs)
      kernel (userSide witnessState) := by
    have hq := he.quiet
    refine ⟨hq.handled, hq.single, ?_, hq.low, fun va hva => hq.lazy va (witness_scope_sub_foot hva)⟩
    intro a ha
    have ⟨hr, hnb⟩ := hq.rseq a ha
    refine ⟨?_, fun va hva => hnb va (witness_scope_sub_foot hva)⟩
    rw [witnessState, patchGprSp_spaceContent]
    exact hr
  exact ⟨rfl, hpending, he.threads, he.signals, he.filter, he.mode, hquiet,
    he.isolated, he.registered, hflags, fun v hv => he.tagged v (witness_scope_sub_foot hv)⟩

private theorem witness_entryU :
    CtSignEntryU witnessLayout witnessArgs witnessImage witnessSk witnessMsg none witnessState := by
  refine ⟨?_, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessLayout witnessState patchGprSp
    simp [cs, stateOf, initial, pcOf, ctKernelEntry, BitVec.add_zero]
  · intro i
    unfold witnessSk
    rw [witnessState, patchGprSp_el0ReadByte?, mkBytes32_get]
    exact ctMem (witness_in_mapped (Or.inl ⟨i.val, i.isLt, rfl⟩))
  · intro i
    unfold witnessMsg
    rw [witnessState, patchGprSp_el0ReadByte?, mkBytes32_get]
    exact ctMem (witness_in_mapped (Or.inr (Or.inl ⟨i.val, i.isLt, rfl⟩)))
  · intro _ hn; cases hn
  · intro i hi
    rw [witnessState, patchGprSp_el0ReadByte?]
    have hm : mapped (witnessLayout.textBase + BitVec.ofNat 64 i) := by
      unfold mapped; rw [witness_code_mapped ⟨i, hi, rfl⟩]; rfl
    exact ctMem hm
  · intro i hi
    rw [witnessState, patchGprSp_el0ReadByte?]
    exact ctMem (witness_rodata_mapped ⟨i, hi, rfl⟩)

private theorem witness_resident :
    CtSignResident witnessLayout witnessArgs witnessState := by
  refine ⟨?_, ?_, ?_⟩
  · intro va h
    rw [witnessState, patchGprSp_el0ReadByte?]
    have hm : mapped va := by
      rcases h with h | h
      · unfold mapped; rw [witness_code_mapped h]; rfl
      · exact witness_data_mapped h
    have r := readMappedOf (bt := .ctKernel) hm
    rw [resetState] at r
    rw [r]; rfl
  · intro va h
    rw [witnessState, patchGprSp_el0FetchPA?]
    have hc := witness_code_mapped h
    obtain ⟨_, _, _, _, _, _, _, _, f⟩ := readbackOf (bt := .ctKernel) va (mapped_of_page hc)
    rw [f (by rw [ex, hc]; rfl)]; rfl
  · intro va h
    rw [witnessState, patchGprSp_el0WritePA?]
    have hrw : pageClass (page va) = some (true, false) := by
      rcases h with h | h
      · exact witness_stack_rw h
      · exact witness_out_rw h
    have w := writeMapped (bt := .ctKernel) (mapped_of_page hrw) (by rw [wr, hrw]; rfl)
    rw [resetState] at w
    unfold IsaWitness.Std.Leak.el0WritePA?
    rw [Option.isSome_map]
    exact w

private theorem witness_host : HostCfg witnessState := by
  have ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get witnessRegs) = 1#1 := by decide +kernel
  have e : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get witnessRegs) = 1#1 := by decide +kernel
  have t : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get witnessRegs) = 1#1 := by decide +kernel
  have i : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get witnessRegs) = 0#1 := by decide +kernel
  have hcore : IsaWitness.Chip.CoreMatches
      (IsaWitness.Chip.GB10.gb10.core IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe) witnessState.regs ∧
      IsaWitness.Chip.CoreMatchesImpdef
      (IsaWitness.Chip.GB10.gb10.core IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe) witnessState.regs :=
    core (bt := .ctKernel)
  have h := CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.hostAt
    (s := witnessState) ⟨IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe, hcore⟩ rfl ns e t i
  rw [witness_reset] at h
  exact h

private theorem patchGprSp_walkRegsEq (s : State) (sp : BitVec 64)
    (g : Vector (BitVec 64) 31) :
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEq
      s.regs (patchGprSp s sp g).regs :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem witness_ifetchAcc_empty :
    ifetchAcc witnessEmpty = ifetchAcc (initial .ctKernel ∅) := rfl

private theorem initial_regs_indep (m : Memory) :
    (initial .ctKernel m).regs = (initial .ctKernel ∅).regs := rfl

private theorem initial_choiceState_indep (m : Memory) :
    (initial .ctKernel m).choiceState = (initial .ctKernel ∅).choiceState := rfl

private theorem initial_choiceOcc_indep (m : Memory) :
    (initial .ctKernel m).choiceOcc = (initial .ctKernel ∅).choiceOcc := rfl

private theorem patchGprSp_initial_regs (m : Memory) (sp : BitVec 64)
    (g : Vector (BitVec 64) 31) :
    (patchGprSp (initial .ctKernel m) sp g).regs =
      { (initial .ctKernel ∅).regs with SP_EL0 := sp, gpr := g } := rfl

private theorem patchGprSp_initial_choiceState (m : Memory) (sp : BitVec 64)
    (g : Vector (BitVec 64) 31) :
    (patchGprSp (initial .ctKernel m) sp g).choiceState =
      (initial .ctKernel ∅).choiceState := rfl

private theorem patchGprSp_initial_choiceOcc (m : Memory) (sp : BitVec 64)
    (g : Vector (BitVec 64) 31) :
    (patchGprSp (initial .ctKernel m) sp g).choiceOcc =
      (initial .ctKernel ∅).choiceOcc := rfl

private theorem patchGprSp_inScope {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : Translate.InScope s va acc c) :
    Translate.InScope (patchGprSp s sp g) va acc c := by
  haveI := SveV1.stepSupplier
  have hs : IsaWitness.ModelIface.Step.TwoRun.WalkCongr.SamePub (fun _ => True)
      s (patchGprSp s sp g) :=
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.samePub_of_sameNonReg
      ⟨patchGprSp_walkRegsEq s sp g, rfl⟩
  have hrv := fun {α : Type} {m : SailM α}
      (hm : IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkCongr m) =>
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.runVal_eq_of_walkCongr hm hs
  refine {
    cfg := (patchGprSp_cfgAt s sp g va).trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled
      c.regime acc.acctype)).symm.trans hI.s1on
    execEL0 := hI.execEL0
    aarch64 := hI.aarch64
    aa64el0 := hI.aa64el0
    noA32 := hI.noA32
    curSS := (hrv (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState
      ())).symm.trans hI.curSS
    noSPE := hI.noSPE
    debugQuiet := by
      have hg := hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
      have hh := hrv (WalkCongrLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
      rw [← hg, ← hh]
      exact hI.debugQuiet
    descMem := hI.descMem
  }

private theorem witness_cfg0 :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
      ifetchAcc (seeReset witnessState) = some acc ∧
      Translate.InScope (seeReset witnessState) (seeReset witnessState).regs._PC acc c ∧
      c.oaBits < 56 := by
  rw [witness_reset]
  have h0 := cfg (bt := .ctKernel)
  obtain ⟨c, acc, hif, hin, hoa⟩ := h0
  have hin' : Translate.InScope witnessState witnessState.regs._PC acc c :=
    patchGprSp_inScope hin
  have h1 : ifetchAcc witnessEmpty = ifetchAcc witnessState :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw hin'
      (patchGprSp_initial_regs (memoryOf .ctKernel) witnessArgs.sp0 (Vector.ofFn witnessX)).symm
      (patchGprSp_initial_choiceState (memoryOf .ctKernel) witnessArgs.sp0 (Vector.ofFn witnessX)).symm
      (congrArg (fun l => l.getD 769 0)
        (patchGprSp_initial_choiceOcc (memoryOf .ctKernel) witnessArgs.sp0 (Vector.ofFn witnessX)).symm)
  have h2 : ifetchAcc (initial .ctKernel ∅) = ifetchAcc cs :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw hin
      (initial_regs_indep (memoryOf .ctKernel)).symm
      (initial_choiceState_indep (memoryOf .ctKernel)).symm
      (congrArg (fun l => l.getD 769 0) (initial_choiceOcc_indep (memoryOf .ctKernel)).symm)
  refine ⟨c, acc, ?_, hin', hoa⟩
  exact h1.symm.trans (witness_ifetchAcc_empty.trans (h2.trans hif))

private theorem patchGprSp_osMaintained {s : State} {sp : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : IsaWitness.Std.Release.OsMaintainedPremises s)
    (hbe : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs)
    (hU : Debug.UserCtx s)
    (hNS : NonSecureCycle s.regs) :
    IsaWitness.Std.Release.OsMaintainedPremises (patchGprSp s sp g) := by
  haveI := IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
  haveI := SveV1.stepSupplier
  have hA := patchGprSp_agree_rebuild s sp g
  have kmcB : KernelMaintainedCfg (patchGprSp s sp g).regs := patchGprSp_software h.software
  have hUB : Debug.UserCtx (patchGprSp s sp g) := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hU
    exact ⟨u1, u2, u3, u4, u5, u6⟩
  have hNSB : NonSecureCycle (patchGprSp s sp g).regs := hNS
  have hOff : Debug.Off (patchGprSp s sp g) := by
    obtain ⟨wv, hw, hde, tda, st⟩ := h.debugOff.noHalt.edscr
    have ew := IsaWitness.Release.Export.CycleKeepsUser.answers_unique hw (IsaWitness.Std.Debug.edscr_answers s)
    have eB : Exception.edscrB (patchGprSp s sp g).regs = Exception.edscrB s.regs := rfl
    have e0 := IsaWitness.Release.Export.CycleKeepsUser.answers_unique h.debugOff.noHalt.edeccr
      (IsaWitness.Std.Debug.edeccr_answers s)
    have hecc := IsaWitness.Std.Debug.edeccr_answers (patchGprSp s sp g)
    rw [show BitVec.slice (Register.OSECCR_EL1.get (patchGprSp s sp g).regs) 0 32 = 0#32 from
      e0.symm] at hecc
    refine ⟨h.debugOff.mdscr, ⟨⟨Exception.edscrB (patchGprSp s sp g).regs,
      IsaWitness.Std.Debug.edscr_answers (patchGprSp s sp g), ?_, ?_, ?_⟩, hecc,
      h.debugOff.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUB hNSB kmcB,
      h.debugOff.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUB hNSB kmcB⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have hMem : IsaWitness.Std.Mem.Store.MemPremises (patchGprSp s sp g) :=
    ⟨h.memCfg.lse2, h.memCfg.noMTE2,
      IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree hA hbe.1 hbe.2.2.1 ⟨0, h.dataBacked.cfg 0⟩
        h.memCfg.noAlignCheck⟩
  have hDB : DataMemoryBacked (patchGprSp s sp g) :=
    patchGprSp_dataBacked h.dataBacked
      (IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hA hbe hbe h.dataBacked.littleEndian)
  exact ⟨kmcB, hOff, h.catchQuiet, ⟨h.cycleReady.emulatorOff, h.cycleReady.edesrZero⟩,
    h.syncCfg, hMem, h.pmuUserOff, h.noStep, hDB⟩

/- D3016. The entry OS premise now requires universal data backing. The access,
residency and frame predicates retain their original virtual-address scopes. -/
private def witnessRam (x : Nat) : Prop :=
  Runtime.Seal.ArchWitness.tables x ∨ Runtime.Seal.ArchWitness.data x

private theorem witness_inside (x : Nat) (hx : witnessRam x) :
    IsaWitness.Release.Export.Gb10Ram.InRam x := by
  apply gb10Ram_of_last_interval
  rcases hx with ht | ⟨p,hp,_,i,hi,rfl⟩
  · unfold Runtime.Seal.ArchWitness.tables Runtime.Seal.ArchWitness.root at ht
    omega
  · omega

private theorem witness_present (x : Nat) (hx : witnessRam x) :
    x ∈ (seeReset witnessState).mem := by
  rw [witness_reset]
  change x ∈ cs.mem
  have hp := (Runtime.Seal.ArchWitness.backed (bt := .ctKernel) hx).1
  rw [Std.ExtHashMap.get?_eq_getElem?] at hp
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr hp

private theorem patchGprSp_memOf (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31) :
    memOf (patchGprSp s sp g) = memOf s := rfl

private theorem witness_walkAll :
    OSWitness.Deploy.LinuxMapAll.WalkAllRamOn witnessRam (seeReset witnessState) := by
  rw [witness_reset]
  intro va c _ hc a d hd i hi
  rw [witnessState, patchGprSp_cfgAt] at hc
  rw [witnessState, patchGprSp_memOf] at hd
  have hb := Runtime.Seal.ArchWitness.reads hc a d hd
  left
  unfold Runtime.Seal.ArchWitness.tables
  omega

private theorem witness_pagesAll :
    OSWitness.Deploy.LinuxMapAll.PagesAllRamOn witnessRam (seeReset witnessState) := by
  rw [witness_reset]
  intro va c _ hc a _ alt halt pa attrs ng gp hok i hi
  rw [witnessState, patchGprSp_cfgAt] at hc
  rw [witnessState, patchGprSp_memOf] at halt
  rcases lowOrFault hc with l | e
  · obtain ⟨q,hq,lo,up⟩ :=
      IsaWitness.ModelIface.Arch.L3A.Tree.tree_ok_page (layout (bt := .ctKernel) l) halt hok
    obtain ⟨n,hn,hclass,rfl⟩ := (mem_leaves _).mp hq
    rw [Nat.mul_comm n] at hclass
    exact .inr ⟨n,hn,hclass,i,hi,by unfold pageBase; omega⟩
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ (by simp [e])] at halt
    simp only [List.mem_singleton] at halt
    subst alt
    cases hok

private theorem witness_memOS :
    CtSignEntryMemOS witnessLayout witnessArgs
      (featureAt (seeReset witnessState).regs) witnessState := by
  have hhost : HostCfg witnessState := witness_host
  have hchip_cs : ChipPremises cs := by
    have h0 : ChipPremises (seeReset cs) := (chip (bt := .ctKernel) (memoryOf .ctKernel)).chip
    rw [resetState] at h0; exact h0
  have hrun_cs : IsaWitness.Release.Export.S3RebuildStart.EntryRun cs := entryRun (bt := .ctKernel) (memoryOf .ctKernel)
  have hos_cs : IsaWitness.Std.Release.OsMaintainedPremises cs :=
    maintained (bt := .ctKernel) (memoryOf .ctKernel) dataBacked
  have hchip : ChipPremises witnessState := patchGprSp_chip hchip_cs
  have hrun : IsaWitness.Release.Export.S3RebuildStart.EntryRun witnessState := patchGprSp_run hrun_cs
  have hemu : ModelEmulatorOff witnessState :=
    patchGprSp_emu (emulator (bt := .ctKernel) (memoryOf .ctKernel))
  have huser : IsaWitness.Release.Export.CycleKeepsUserOk.userP witnessState :=
    patchGprSp_user (Runtime.Seal.ArchWitness.user (bt := .ctKernel) (memoryOf .ctKernel))
  have hrdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset witnessState) := by
    rw [witness_reset]
    exact patchGprSp_rdd (readDescDisjoint (bt := .ctKernel))
  have hwalks : FetchBackedScope (ctCodeScope witnessLayout) (seeReset witnessState) := by
    rw [witness_reset]
    intro va _ c hc a ha i hi
    rw [witnessState, patchGprSp_cfgAt] at hc
    change cfgAt (stateOf .ctKernel) va = some c at hc
    rw [← resetState] at hc
    have hfb := fetchBacked (bt := .ctKernel) va c hc a ha i hi
    rw [resetState] at hfb
    have hmem : ∀ (s : State) (sp : BitVec 64) (g : Vector (BitVec 64) 31),
        (patchGprSp s sp g).mem = s.mem := fun _ _ _ => rfl
    rw [witnessState, hmem]
    exact hfb
  have hnorm : ∀ va, ctDataScope witnessLayout witnessArgs va →
      (Translate.el0ReadByte? (seeReset witnessState) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset witnessState) va := by
    rw [witness_reset]
    intro va hdata _
    rw [witnessState, patchGprSp_normalLeaf]
    have hnm := normalMapped (bt := .ctKernel) (witness_data_mapped hdata)
    rw [resetState] at hnm
    exact hnm
  have hbe_cs : IsaWitness.Std.LdstKit.BigEnd.bigEndPre cs.regs :=
    ⟨hrun_cs.el0, hrun_cs.aarch64, hchip_cs.noAArch32Above, hchip_cs.aa64el0⟩
  have hU_cs : Debug.UserCtx cs :=
    ⟨hrun_cs.el0, hrun_cs.aarch64, hchip_cs.noAArch32Above, hchip_cs.securityEncoding,
     hchip_cs.aa64el0, hchip_cs.census.pmuCounters⟩
  have hos_full : IsaWitness.Std.Release.OsMaintainedPremises (seeReset witnessState) := by
    rw [witness_reset]
    exact patchGprSp_osMaintained hos_cs hbe_cs hU_cs hchip_cs.nonSecure
  have htotal : ∀ va : BitVec 64, (cfgAt (seeReset witnessState) va).isSome := by
    intro va
    rw [witness_reset, witnessState, patchGprSp_cfgAt]
    exact Runtime.Seal.ArchWitness.total va
  have hDB : DataMemoryBacked (seeReset witnessState) :=
    dataMemoryBacked_of_gb10_linuxMapAll witness_inside witness_present
      (fun va _ => htotal va) witness_cfgUpper witness_walkAll witness_pagesAll
      hrdd hos_full.software.e0pd1 (by rw [witness_reset]; exact hchip.nonSecure.1)
      (by rw [witness_reset]; exact ⟨hrun.el0,hrun.aarch64,hchip.noAArch32Above,hchip.aa64el0⟩)
      (by change featureAt witnessRegs .FEAT_NV2 = false; decide +kernel)
      witness_hostVhe witness_e0eZero
  have hos : IsaWitness.Std.Release.OsMaintainedPremises (seeReset witnessState) :=
    { hos_full with dataBacked := hDB }
  have hctrl : CertiFFI.Card.OS.Standard.Controls (featureAt (seeReset witnessState).regs)
      (seeReset witnessState) :=
    ⟨IsaWitness.Release.Export.OS.Standard.Soft.ofMaintained hos.software, witness_idView⟩
  have hnv2 : featureAt witnessRegs .FEAT_NV2 = false := by decide +kernel
  refine ⟨witness_disjoint, hrdd, hwalks, hnorm, hos, ?_, ?_, hctrl, ?_, ?_, ?_, ?_, witness_cfg0,
    witness_hostVhe, witness_e0eZero, witness_cfgUpper, by rw [witness_reset]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness_reset]; exact hhost
  · rw [witness_reset]; exact hchip
  · rw [witness_reset]; exact hrun
  · rw [witness_reset]; unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
  · rw [witness_reset]; exact hemu
  · rw [witness_reset]; exact huser
  · rw [witness_reset]; rfl
  · exact ⟨by change featureAt witnessRegs .FEAT_DIT = true; decide +kernel,
           by change featureAt witnessRegs .FEAT_SSBS = true; decide +kernel⟩
  · exact ⟨by change featureAt witnessRegs .FEAT_NV2 = false; exact hnv2,
           by change featureAt witnessRegs .FEAT_GCS = false; decide +kernel,
           by change featureAt witnessRegs .FEAT_PMUv3_ICNTR = false; decide +kernel⟩
  · change Register.__tlb_enabled.get witnessRegs = false; decide +kernel
  · exact fun h => ArmFull.__InstrEnc.noConfusion h

private theorem witness_onCore : OnCore witnessState := by
  refine ⟨IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe, ?_⟩
  have h := (core (bt := .ctKernel)).1
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem witness_accessOK :
    EntryY.AccessOK (ctFullScope witnessLayout witnessArgs) kernel witnessState :=
  patchGprSp_accessOK (bootAccess (bt := .ctKernel))

/-- Retain the concrete indices for transport to other entry buffers. -/
theorem witnessFacts :
    CtSignX witnessLayout witnessArgs witnessImage (featureAt (seeReset witnessState).regs)
      witnessSk witnessMsg none record kernel witnessState ∧
    OnCore witnessState ∧ EntryY.AccessOK (ctFullScope witnessLayout witnessArgs) kernel witnessState :=
  ⟨⟨witness_env, witness_entryU, witness_memOS, witness_resident⟩,
   witness_onCore, witness_accessOK⟩

/-- **D2934 Joint Witness (Non-Vacuity)**: `CtSignX`, `OnCore`, and `EntryY.AccessOK` over
`ctFullScope L a` are jointly inhabited on a concrete GB10-shaped state. -/
theorem ctSignEntryWitness :
    ∃ L a img F₀ sk msg nd r k s,
      CtSignX L a img F₀ sk msg nd r k s ∧
      OnCore s ∧
      EntryY.AccessOK (ctFullScope L a) k s :=
  ⟨witnessLayout, witnessArgs, witnessImage,
   featureAt (seeReset witnessState).regs,
   witnessSk, witnessMsg, none, record, kernel, witnessState,
   witnessFacts⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
