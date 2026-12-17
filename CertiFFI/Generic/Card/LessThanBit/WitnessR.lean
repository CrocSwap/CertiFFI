/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Witness
public import IsaWitness.Release.Export.LtbSealWitnessRChip
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.View
/-!
# CertiFFI.Generic.Card.LessThanBit.WitnessR

The IsaWitness-level part of the A2 witness (Doug D2100; surge): the state facts the signer's
`CardClosedWitness` instantiates (C-card: only `CertiFFI.Generic.Card` modules import IsaWitness).

* `stR := LtbSealWitnessR.stS`: the W11 witness page with the card's code at VA `0x80` and the
  seal frame record's saved LR `lbW + 0x12e91c` at VA `8`, every GPR 0, PC `0x80`. With the
  wrapped load base `lbW = 0x80 - 0x1a5240 mod 2^64`, `stR` is a card entry at base
  `lbW + 0x1a5240 = 0x80`, `lb = lbW` (`cardEntryU_stR`, `sealed_stR`, `cardEntryS_stR`,
  `residentX_stR`), and the Linux launch admits it (`launchRegs_stR`, `resumeBase_stR`).
  Degenerate as `LessThanBit.Witness` (objects alias at VA 0, `ret = 0`).
* `sAt pc`: a launch state with no EL0 memory (stage 1 off, no translation configuration):
  `el0Read_none`, so the user view's memory is empty and a launch record's `stored` bytes are its
  content; at the signer's ELF entry `pcL = lbW + 0x12e140` the Linux launch admits it
  (`launchRegs_sL`, `resumeBase_sL`).
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open IsaWitness.Release.Export
open CertiFFI.Generic.Card.LessThanBit

/-- The witness state. -/
abbrev stR : State := LtbSealWitnessR.stS

/-- The wrapped load base: `0x80 - 0x1a5240 mod 2^64` (kernel half). -/
def lbW : BitVec 64 := 0xffffffffffe5ae40#64

theorem lbW_eq : lbW = LtbSealWitnessR.lbR := rfl

/-- The seal record's saved LR at VA `8`: `lbW + 0x12e91c`. -/
def sealLRW : BitVec 64 := 0xfffffffffff8975c#64

theorem sealLRW_eq : sealLRW = LtbSealWitnessR.sealLR := by decide

/-- The witness's EL0 ID view (the deployment's `F₀`). -/
def F0W : ArmFull.Feature → Bool := featureAt stR.regs

/-- The lessThanBit card in the signer image: entry offset `0x1a5240`, 140 bytes. -/
def imgR : Image := ⟨0x1a5240, 140, codeBytes⟩

theorem el_stR : stR.regs.PSTATE.EL = 0#2 := LtbSealWitnessR.el

theorem pc_stR : (userRegs stR).pc = 0x80#64 := by
  simp only [userRegs, LtbSealWitnessR.el]; exact LtbSealWitnessR.pc

private theorem addr_ofNat (m k : Nat) :
    addr (BitVec.ofNat 64 m) k = BitVec.ofNat 64 (m + k) := by
  unfold addr; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem start_80 : imgR.start lbW = BitVec.ofNat 64 0x80 := by
  show addr lbW 0x1a5240 = _; unfold addr; decide

theorem base_80 : lbW + 0x1a5240#64 = 0x80#64 := by decide

private theorem pageByte_all :
    (List.range 140).all
      (fun k => LtbSealWitnessR.pageByte (0x80 + k) == codeBytes.getD k 0) = true := by
  decide +kernel

private theorem pageByte_code (k : Nat) (hk : k < 140) :
    LtbSealWitnessR.pageByte (0x80 + k) = codeBytes.getD k 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp pageByte_all k (List.mem_range.mpr hk))

private theorem view_eq : OSWitness.Standard.abiView (userSide stR) = SvebAbiView.abiView stR :=
  OSWitness.Standard.abiView_userSide _ LtbSealWitnessR.el

private theorem witness_mem (n : Nat) (hn : n < 0x180) :
    (SvebAbiView.abiView stR).mem (BitVec.ofNat 64 n) = some (LtbSealWitnessR.pageByte n) :=
  (LtbSealWitnessR.readByte n hn).1

private theorem witness_exec (n : Nat) (hn : n < 0x180) :
    (SvebAbiView.abiView stR).exec (BitVec.ofNat 64 n) = true := by
  rw [SvebAbiView.abiView_exec]; exact (LtbSealWitnessR.readByte n hn).2

/-- The page's bytes `[m, m + n)` as a little-endian number. -/
private def pageNatR (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (LtbSealWitnessR.pageByte m).toNat + 256 * pageNatR (m + 1) n

private theorem readLE_page : ∀ (n m : Nat), m + n ≤ 0x180 →
    readLE (SvebAbiView.abiView stR) (BitVec.ofNat 64 m) n = some (pageNatR m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_page n (m + 1) (by omega)
    simp [readLE, witness_mem m (by omega), addr_ofNat, ih, pageNatR]

/-- The object at VA 0: limb 0 is the seal record's saved LR, the others are 0. -/
private theorem obj : ∀ i < 4, read64 (SvebAbiView.abiView stR)
    (addr (BitVec.ofNat 64 0) (8 + 8 * i)) =
      some ([sealLRW, 0#64, 0#64, 0#64].getD i 0) := by
  intro i hi
  unfold read64
  rw [addr_ofNat, readLE_page 8 _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **The user-side entry facts at `stR`**, at the claims' base `lbW + 0x1a5240` and
`lb = lbW`, image `imgR`. -/
theorem cardEntryU_stR :
    CardEntryU sealLRW 0 0 0 sealLRW 0 0 0 (lbW + 0x1a5240#64)
      0#64 0#64 0#64 lbW imgR (userSide stR) where
  pc := by
    rw [base_80, view_eq, SvebAbiView.abiView_pc _ LtbSealWitnessR.el]; exact LtbSealWitnessR.pc
  x0 := by rw [view_eq]; exact LtbSealWitnessR.x0
  x1 := by rw [view_eq]; exact LtbSealWitnessR.x1
  x30 := by rw [view_eq]; exact LtbSealWitnessR.x30
  retOut := by rw [base_80]; decide
  retLine := by
    rw [base_80]
    rintro ⟨k, hk, h⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  retLow := by decide
  code := by
    rw [view_eq]
    refine ⟨rfl, fun k hk => ?_⟩
    have hk' : k < 140 := hk
    have e : addr (imgR.start lbW) k = BitVec.ofNat 64 (0x80 + k) := by
      rw [start_80, addr_ofNat]
    rw [e]
    refine ⟨?_, witness_exec _ (by omega)⟩
    rw [witness_mem _ (by omega), pageByte_code k hk']
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (show k < codeBytes.length from hk)]
    rfl
  codeIs := rfl
  start := by rw [start_80, base_80]
  objA := by rw [view_eq]; exact obj
  objB := by rw [view_eq]; exact obj
  boundA := by decide
  boundB := by decide
  boundBase := by rw [base_80]; decide
  align := by rw [base_80]; decide
  btype := by
    show (OSWitness.Machine.userRegs stR).btype = 0#2
    simp [OSWitness.Machine.userRegs, LtbSealWitnessR.el, LtbSealWitnessR.btype]
  il := by
    show (OSWitness.Machine.userRegs stR).il = 0#1
    simp [OSWitness.Machine.userRegs, LtbSealWitnessR.el, LtbSealWitnessR.il]

/-- **The seal marker at `stR`**: the chain `[0]` from `x29 = 0`; the saved-LR slot (VA 8) holds
`lbW + 0x12e91c`. -/
theorem sealed_stR : Sealed lbW 0x12e91c (userSide stR) := by
  unfold Sealed; rw [view_eq]
  have h29 : stR.regs.gpr[29] = 0#64 := by decide +kernel
  refine ⟨[0#64], congrArg some h29.symm, fun i _ _ _ h => by simp at h, 0#64, rfl, ?_⟩
  rw [show addr lbW 0x12e91c = sealLRW by
    show addr lbW 0x12e91c = _; unfold addr; decide]
  exact obj 0 (by omega)

private theorem objVA (p i : Nat) (_hp : p + 40 < 2 ^ 64) (_hi : i < 32) :
    BitVec.ofNat 64 p + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (p + 8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

/-- **The system-side entry facts at `stR`.** -/
theorem cardEntryS_stR : CardEntryS (lbW + 0x1a5240#64) 0#64 0#64 stR := by
  rw [base_80]
  exact {
    rdd := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.readDescDisjoint
    leafA := fun i hi _ => by
      rw [LtbSealWitnessR.seeReset_stS, objVA 0 i (by omega) hi]
      exact LtbSealWitnessR.normalLeaf _ (by omega)
    leafB := fun i hi _ => by
      rw [LtbSealWitnessR.seeReset_stS, objVA 0 i (by omega) hi]
      exact LtbSealWitnessR.normalLeaf _ (by omega)
    walks := by
      rw [LtbSealWitnessR.seeReset_stS]
      intro j _ c hc
      exact LtbSealWitnessR.readsBacked _ c hc _
    host := by
      rw [LtbSealWitnessR.seeReset_stS]; unfold HostCfg
      exact ⟨LtbSealWitnessR.regime, LtbSealWitnessR.tge, LtbSealWitnessR.irq⟩
    chip := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.chip
    os := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.maintained
    feat := ⟨by decide +kernel, by decide +kernel⟩
    run := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.entryRun
    cfgScope := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.cfgScope
    emu := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.emu
    user := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.userP
    cfg0 := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.cfg0
    btypeNext := by rw [LtbSealWitnessR.seeReset_stS]; exact LtbSealWitnessR.btypeNext }

private theorem codeVA (j : Nat) (_hj : j < 140) :
    0x80#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x80 + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **Residency at `stR`**: every byte of `Fc` reads at EL0, every code byte fetches. -/
theorem residentX_stR : ResidentX (lbW + 0x1a5240#64) 0#64 0#64 stR := by
  rw [base_80]
  refine ⟨?_, fun j hj => ?_⟩
  · rintro va (⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · rw [codeVA j hj, (LtbSealWitnessR.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (LtbSealWitnessR.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (LtbSealWitnessR.readByte _ (by omega)).1]; rfl
  · rw [codeVA j hj]; exact (LtbSealWitnessR.readByte _ (by omega)).2

private theorem userMem (n : Nat) (hn : n < 0x180) :
    (userSide stR).mem (BitVec.ofNat 64 n) = some (LtbSealWitnessR.pageByte n) :=
  (congrFun (congrArg View.mem view_eq) _).trans (witness_mem n hn)

private theorem inc1 (m : Nat) :
    BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem readLE_user : ∀ (n m : Nat), m + n ≤ 0x180 →
    OSWitness.Linux.readLE (userSide stR).mem (BitVec.ofNat 64 m) n = some (pageNatR m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_user n (m + 1) (by omega)
    simp [OSWitness.Linux.readLE, userMem m (by omega), inc1 m, ih, pageNatR]

/-- `rseq_cs` of an rseq area at `0x140` reads `0` at `stR`. -/
theorem rseqCs_stR : OSWitness.Linux.readLE (userSide stR).mem (0x140#64 + 8#64) 8 = some 0 := by
  rw [show (0x140#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 0x148 from rfl,
    readLE_user 8 0x148 (by omega)]
  exact congrArg some (by decide +kernel)


theorem launchRegs_stR :
    OSWitness.Linux.LaunchRegs (userRegs stR)
      (OSWitness.Standard.V1LaunchK.launchAuxv (userRegs stR).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => OSWitness.Standard.V1LaunchK.launchAuxv_entry _⟩

theorem resumeBase_stR : ResumeBase stR := by unfold ResumeBase; decide +kernel

theorem btype_stR : stR.regs.PSTATE.BTYPE = 0#2 := LtbSealWitnessR.btype
theorem dit_stR : stR.regs.PSTATE.DIT = 0#1 := LtbSealWitnessR.dit
theorem ssbs_stR : stR.regs.PSTATE.SSBS = 1#1 := LtbSealWitnessR.ssbs

/-! ## A launch state with no EL0 memory -/


/-- The launch registers: every GPR, vector and FP control/status register 0, `SP_EL0 = 0`, PC
`pc`, EL0, AArch64, `SSBS = 1`. -/
def regsL (pc : BitVec 64) : ArmFull.Regs :=
  { (default : ArmFull.Regs) with
    gpr := Vector.replicate 31 0#64
    _Z := Vector.replicate 32 0#2048
    FPCR := 0#64
    FPSR := 0#64
    SP_EL0 := 0#64
    _PC := pc
    bank_BitVec_64 := fun _ => 0#64
    PSTATE := { (default : ArmFull.Regs).PSTATE with
      EL := 0#2, nRW := 0#1, SS := 0#1, BTYPE := 0#2, DIT := 0#1, SSBS := 1#1,
      N := 0#1, Z := 0#1, C := 0#1, V := 0#1 } }

/-- A launch state with no memory and stage-1 translation off at EL0, PC `pc`. -/
def sAt (pc : BitVec 64) : State := { (default : State) with regs := regsL pc }

section Empty
open IsaWitness.Std.Translate Sail ArmFull ArmFull.Functions
set_option maxRecDepth 20000

private theorem pcfree (pc va : BitVec 64) : cfgAt (sAt pc) va = cfgAt (sAt 0#64) va := by
  unfold sAt regsL; rfl

private theorem regime0 : runVal (TranslationRegime EL0) (sAt 0#64) = some .Regime_EL10 := by
  have hmap : (runVal (TranslationRegime EL0) (sAt 0#64)).map Regime.ctorIdx = some 4 := by
    decide +kernel
  cases h : runVal (TranslationRegime EL0) (sAt 0#64) with
  | none => rw [h] at hmap; cases hmap
  | some r => rw [h] at hmap; cases r <;> first | rfl | (exfalso; revert hmap; decide)

private theorem s1off0 :
    runVal (AArch64_S1Enabled .Regime_EL10 .AccessType_GPR) (sAt 0#64) = some false := by
  decide +kernel

/-- No VA has an EL0 translation configuration at `sAt pc`. -/
private theorem cfgAt_none (pc va : BitVec 64) : cfgAt (sAt pc) va = none := by
  rw [pcfree]; unfold cfgAt; rw [regime0]
  simp only [need]
  rfl

/-- **The user memory at `sAt pc` is empty.** -/
theorem el0Read_none (pc va : BitVec 64) : el0ReadByte? (sAt pc) va = none := by
  unfold el0ReadByte?; rw [cfgAt_none]; rfl

end Empty

theorem el_sAt (pc : BitVec 64) : (sAt pc).regs.PSTATE.EL = 0#2 := rfl

theorem pc_sAt (pc : BitVec 64) : (sAt pc).regs._PC = pc := rfl

/-- The user view at `sAt pc` has no memory. -/
theorem userMem_sAt (pc va : BitVec 64) : (userSide (sAt pc)).mem va = none :=
  el0Read_none pc va

/-- The ELF entry of the signer image at `lbW` (entry offset `0x12e140`): `lbW + 0x12e140`. -/
def pcL : BitVec 64 := 0xfffffffffff88f80#64

theorem pcL_eq : pcL = lbW + 0x12e140#64 := by decide

/-- The launch state at the ELF entry. -/
abbrev sL : State := sAt pcL

theorem launchRegs_sL :
    OSWitness.Linux.LaunchRegs (userRegs sL)
      (OSWitness.Standard.V1LaunchK.launchAuxv (userRegs sL).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => OSWitness.Standard.V1LaunchK.launchAuxv_entry _⟩

theorem resumeBase_sL : ResumeBase sL := by unfold ResumeBase; decide +kernel

theorem pc_sL : (userRegs sL).pc = pcL := rfl

end CertiFFI.Generic.Card.LessThanBit.WitnessR
