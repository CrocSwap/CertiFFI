/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Cycle.ScopedMemory
public import IsaWitness.Release.Export.Assumptions.Routes
public import CertiFFI.Card.OS.Standard.ObserverControls
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

/-! D2929/D2930/D2934: Program-specific entry-state memory and OS/observer-control bundle
for the purpose-built constant-time secp256k1 signing kernel (`ct_ecdsa_sign_envelope` /
`ct_ecdsa_sign_inner`, D2902/D2917).

Co-owned by `trust-23-b467` (memory/OS/observer controls) and `runtime-arch-790c` (E1 wiring).
Uses `ScopedDataMemoryBacked` over `ctFullScope L a` (kernel `.text`, kernel `.rodata` tables,
fixed 4128 B envelope+inner stack frame, and caller input/output buffers) with zero
`[vvar]`/`[vdso]` claim. -/
open IsaWitness.Release.Export.Bridge.Cycle (FetchBackedScope)
open IsaWitness.Release.Export.Bridge.Cycle.MemoryCover (cfgAt_total_of_pair littleEndian_of_vhe_e0e tablesProtected_of_readDescDisjoint upper_alts_fault upper_walk_empty)
open IsaWitness.Release.Export.OS.Standard (Soft)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open ArmFull ArmFull.Functions
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Standard.V1Cfg
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Bridge.Cycle
open CertiFFI.Card.Bridge.Cycle.MemoryCover
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.OS.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt.Entry (HostCfg)
set_option autoImplicit false

/-- Linked ELF bounds for the CT signing kernel (`ct_kernel/`). -/
structure CtKernelLayout where
  textBase   : BitVec 64
  textLen    : Nat
  rodataBase : BitVec 64
  rodataLen  : Nat
  envOff     : Nat         -- offset of `ct_ecdsa_sign_envelope` inside `.text`
  innerOff   : Nat         -- offset of `ct_ecdsa_sign_inner` inside `.text`
  gTableOff  : Nat         -- offset of `CT_G_TABLE[16]` (1152 B) inside `.rodata`
  sha256KOff : Nat         -- offset of `SHA256_K[64]` (256 B) inside `.rodata`
  gTable_in  : gTableOff + 1152 ≤ rodataLen
  sha256K_in : sha256KOff + 256 ≤ rodataLen
  env_in      : envOff + 4 ≤ textLen
  inner_in    : innerOff + 4 ≤ textLen
  text_align  : textBase.toNat % 4 = 0
  env_align   : envOff % 4 = 0
  inner_align : innerOff % 4 = 0

/-- Caller-supplied arguments and stack pointer at entry to `ct_ecdsa_sign_envelope`. -/
structure CtSignArgs where
  sig65     : BitVec 64    -- x0: 65 B writable output buffer
  sk        : BitVec 64    -- x1: 32 B read-only secret key input
  msg       : BitVec 64    -- x2: 32 B read-only message hash input
  ndata     : BitVec 64    -- x3: 32 B optional read-only extra data (valid iff `hasNdata ≠ 0`)
  hasNdata  : BitVec 32    -- x4[31:0]
  sp0       : BitVec 64    -- SP at `ct_ecdsa_sign_envelope` entry
  ret       : BitVec 64    -- x30 return address
  sp_align  : sp0.toNat % 16 = 0
  sp_room   : 4128 ≤ sp0.toNat  -- 32 B envelope frame + 4096 B inner/R2 scrub window
  ret_align : ret.toNat % 4 = 0
  ret_low   : ret.toNat < 2 ^ 55

/-- Byte-range membership helper. -/
def inRange (base : BitVec 64) (len : Nat) (va : BitVec 64) : Prop :=
  ∃ i < len, va = base + BitVec.ofNat 64 i

def ctCodeScope   (L : CtKernelLayout) (va : BitVec 64) : Prop := inRange L.textBase L.textLen va
def ctRodataScope (L : CtKernelLayout) (va : BitVec 64) : Prop := inRange L.rodataBase L.rodataLen va
def ctEnvStack    (a : CtSignArgs)     (va : BitVec 64) : Prop := inRange (a.sp0 - 4128#64) 4128 va
def ctInnerStack  (spInner : BitVec 64)(va : BitVec 64) : Prop := inRange (spInner - 4096#64) 4096 va
def ctOutScope    (a : CtSignArgs)     (va : BitVec 64) : Prop := inRange a.sig65 65 va
def ctInScope     (a : CtSignArgs)     (va : BitVec 64) : Prop :=
  inRange a.sk 32 va ∨ inRange a.msg 32 va ∨ (a.hasNdata ≠ 0#32 ∧ inRange a.ndata 32 va)

def ctDataScope (L : CtKernelLayout) (a : CtSignArgs) (va : BitVec 64) : Prop :=
  ctRodataScope L va ∨ ctEnvStack a va ∨ ctInScope a va ∨ ctOutScope a va

/-- Full VA scope `P` passed to `ScopedDataMemoryBacked` (TagClosed under TBI0 = 1). -/
def ctFullScope (L : CtKernelLayout) (a : CtSignArgs) : BitVec 64 → Prop :=
  TagClosed (fun va => ctCodeScope L va ∨ ctDataScope L a va)

/-- Allowed writable region during `ct_ecdsa_sign_envelope`: fixed 4128 B stack + 65 B `sig65`. -/
def ctWriteScope (a : CtSignArgs) (va : BitVec 64) : Prop :=
  ctEnvStack a va ∨ ctOutScope a va

/-- Pairwise disjointness of writable regions (`stack`, `sig65`) from each other and from
all read-only regions (`sk`, `msg`, `ndata`, `.rodata`, `.text`), plus low-half `< 2^48`.
Read-only inputs (`sk`, `msg`, `ndata`) may freely alias. -/
structure CtSignDisjoint (L : CtKernelLayout) (a : CtSignArgs) : Prop where
  stack_out    : ∀ va, ctEnvStack a va → ¬ ctOutScope a va
  stack_in     : ∀ va, ctEnvStack a va → ¬ ctInScope a va
  stack_rodata : ∀ va, ctEnvStack a va → ¬ ctRodataScope L va
  stack_code   : ∀ va, ctEnvStack a va → ¬ ctCodeScope L va
  out_in       : ∀ va, ctOutScope a va → ¬ ctInScope a va
  out_rodata   : ∀ va, ctOutScope a va → ¬ ctRodataScope L va
  out_code     : ∀ va, ctOutScope a va → ¬ ctCodeScope L va
  ret_out      : ¬ ctCodeScope L a.ret
  low_half     : ∀ va, ctCodeScope L va ∨ ctDataScope L a va → va.toNat < 2 ^ 48

/-- Every VA `< 2^48` is in the low half (`bit 55 = 0`). -/
theorem bit55_false_of_lt_48 {va : BitVec 64} (h : va.toNat < 2 ^ 48) :
    va.getLsbD 55 = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : va.toNat / 2 ^ 55 = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))
  rw [hdiv]
  rfl

/-- Under `CtSignDisjoint`, the `ct_ecdsa_sign_envelope` entry PC lies in the low half. -/
theorem CtSignDisjoint.env_pc_low {L : CtKernelLayout} {a : CtSignArgs}
    (h : CtSignDisjoint L a) :
    (L.textBase + BitVec.ofNat 64 L.envOff).getLsbD 55 = false := by
  apply bit55_false_of_lt_48
  exact h.low_half _ (Or.inl ⟨L.envOff, by have := L.env_in; omega, rfl⟩)

/-- Every byte of `ctFullScope L a` lies in the low half (`bit 55 = 0`) because `TagEq`
preserves bits `[55:0]`. -/
theorem CtSignDisjoint.fullScope_low {L : CtKernelLayout} {a : CtSignArgs}
    (h : CtSignDisjoint L a) {va : BitVec 64} (hva : ctFullScope L a va) :
    va.getLsbD 55 = false := by
  obtain ⟨y, hy, hteq⟩ := hva
  have hylow : y.getLsbD 55 = false := bit55_false_of_lt_48 (h.low_half y hy)
  have hbit : va.getLsbD 55 = y.getLsbD 55 := by
    have h1 : (IsaWitness.Release.Export.KitMem.untag va).getLsbD 55 = va.getLsbD 55 := by
      simp [IsaWitness.Release.Export.KitMem.untag]
    have h2 : (IsaWitness.Release.Export.KitMem.untag y).getLsbD 55 = y.getLsbD 55 := by
      simp [IsaWitness.Release.Export.KitMem.untag]
    rw [← h1, ← h2]
    exact congrArg (fun w : BitVec 64 => w.getLsbD 55) hteq
  exact hbit.trans hylow

/-- Entry-state memory, hardware, and OS/observer-control bundle for `ct_ecdsa_sign_envelope`
(D2929/D2930). Requires PSTATE.BTYPE = 0 at entry. Uses `ScopedDataMemoryBacked (ctFullScope L a)` with zero `[vvar]`/`[vdso]` claim. -/
structure CtSignEntryMemOS (L : CtKernelLayout) (a : CtSignArgs)
    (F₀ : ArmFull.Feature → Bool) (s : State) : Prop where
  disjoint   : CtSignDisjoint L a
  rdd        : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  walks      : FetchBackedScope (ctCodeScope L) (seeReset s)
  normalData : ∀ va, ctDataScope L a va →
                 (Translate.el0ReadByte? (seeReset s) va).isSome →
                 IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va
  os         : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  host       : HostCfg (seeReset s)
  chip       : ChipPremises (seeReset s)
  controls   : CertiFFI.Card.OS.Standard.Controls F₀ (seeReset s)
  run        : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope   : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu        : ModelEmulatorOff (seeReset s)
  user       : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0       : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
                 Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  hostVhe    : IsaWitness.Std.SimdAccess.hostAt (seeReset s).regs = true
  e0eZero    : _get_SCTLRType_E0E (Register.SCTLR_EL2.get (seeReset s).regs) = 0#1
  cfgUpper   : (Translate.cfgAt (seeReset s) (1#64 <<< 55)).isSome
  btype : (seeReset s).regs.PSTATE.BTYPE = 0#2
  btypeNext  : Register.BTypeNext.get (seeReset s).regs = 0#2
  feat       : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  featOff    : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
                 featureAt s.regs .FEAT_PMUv3_ICNTR = false
  tlb        : Register.__tlb_enabled.get s.regs = false
  a64        : s.regs.«__ThisInstrEnc» ≠ .__T16

/-- Universal `tablesProtected` (`pages.disj`) discharged directly from `rdd` (`D-READDESCDISJ`). -/
theorem CtSignEntryMemOS.tablesProtected {L : CtKernelLayout} {a : CtSignArgs}
    {F₀ : ArmFull.Feature → Bool} {s : State} (m : CtSignEntryMemOS L a F₀ s) :
    ∀ (va : BitVec 64) c, cfgAt (seeReset s) va = some c →
    ∀ acc : Access, acc.fetch = false → acc.write = true →
    ∀ alt ∈ (translate c (memOf (seeReset s)) acc va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', cfgAt (seeReset s) va' = some c' →
    ∀ acc' : Access,
    ∀ d ∈ (translate c' (memOf (seeReset s)) acc' va').reads,
      pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa :=
  tablesProtected_of_readDescDisjoint m.rdd

/-- Universal `littleEndian` across all `AccessType` discharged from `chip` + `run` +
`FEAT_NV2 = false` + VHE `hostAt` + 1-bit `SCTLR_EL2.E0E = 0`. -/
theorem CtSignEntryMemOS.littleEndian {L : CtKernelLayout} {a : CtSignArgs}
    {F₀ : ArmFull.Feature → Bool} {s : State} (m : CtSignEntryMemOS L a F₀ s) :
    ∀ k : AccessType, runVal (BigEndian k) (seeReset s) = some false :=
  littleEndian_of_vhe_e0e
    ⟨m.run.el0, m.run.aarch64, m.chip.noAArch32Above, m.chip.aa64el0⟩
    m.featOff.1 m.hostVhe m.e0eZero

/-- Full `cfgAt` totality discharged from `cfg0` (when entry PC is low-half) + `cfgUpper`. -/
theorem CtSignEntryMemOS.cfgAt_total {L : CtKernelLayout} {a : CtSignArgs}
    {F₀ : ArmFull.Feature → Bool} {s : State} (m : CtSignEntryMemOS L a F₀ s)
    (hpcLow : (seeReset s).regs._PC.getLsbD 55 = false) :
    ∀ va : BitVec 64, (cfgAt (seeReset s) va).isSome := by
  obtain ⟨_, _, _, hscope, _⟩ := m.cfg0
  exact cfgAt_total_of_pair hscope.cfg hpcLow m.cfgUpper

/-- Upper-half (`va[55] = 1`) walks and data translations are vacuously empty. -/
theorem CtSignEntryMemOS.upper_vacuous {L : CtKernelLayout} {a : CtSignArgs}
    {F₀ : ArmFull.Feature → Bool} {s : State} (m : CtSignEntryMemOS L a F₀ s)
    {va : BitVec 64} {c : Cfg} (hc : cfgAt (seeReset s) va = some c)
    (hup : va.getLsbD 55 = true) (acc : Access) :
    (translate c (memOf (seeReset s)) acc va).reads = [] ∧
    ∀ alt ∈ (translate c (memOf (seeReset s)) acc va).alts,
      ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp := by
  have he0pd := upper_e0pd hc hup m.chip.nonSecure.1 m.os.software.e0pd1
  exact ⟨upper_walk_empty c _ acc va he0pd, upper_alts_fault c _ acc va he0pd⟩

/-- Observer controls (`Soft`, `ExtDebugQuiet`, `EL0.EL0`) extracted from `os.software` + `run`. -/
theorem CtSignEntryMemOS.observerControls {L : CtKernelLayout} {a : CtSignArgs}
    {F₀ : ArmFull.Feature → Bool} {s : State} (m : CtSignEntryMemOS L a F₀ s) :
    Soft (seeReset s) ∧ ExtDebugQuiet (seeReset s) ∧ EL0.EL0 (seeReset s) :=
  ⟨m.controls.soft, extDebug_of_maintained m.os.software, m.controls.soft.el0 m.run.el0 m.run.aarch64⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
