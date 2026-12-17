/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Witness
public import IsaWitness.Release.Export.LtbSealWitnessR2Chip
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.View
/-!
# CertiFFI.Generic.Card.LessThanBit.WitnessR

The IsaWitness-level part of the A2 witness (Doug D2100; surge): the state facts the signer's
`CardClosedWitness` instantiates (C-card: only `CertiFFI.Generic.Card` modules import IsaWitness).

* `stR := LtbSealWitnessR2.stS`: the W11 witness page with the card's code at VA `0x80` and the
  seal frame record's saved LR `LtbSealWitnessR2.sealLR` at VA `8`, every GPR 0, PC `0x80`.
  For the image's card offset `cardOff` and seal offset `sealOff` (parameters, no image
  literals here, Doug D2177), with the wrapped load base `lbW cardOff = 0x80 - cardOff` and the
  hypothesis `SealAt cardOff sealOff` (`lbW cardOff + sealOff` is the state's saved LR, closed by
  `decide` at the program's named constants), `stR` is a card entry at base
  `lbW cardOff + cardOff = 0x80`, `lb = lbW cardOff` (`cardEntryU_stR`, `sealed_stR`,
  `cardEntryS_stR`, `residentX_stR`), and the Linux launch admits it (`launchRegs_stR`,
  `resumeBase_stR`).
  Degenerate as `LessThanBit.Witness` (objects alias at VA 0, `ret = 0`).
* `sAt pc`: a launch state with no EL0 memory (stage 1 off, no translation configuration):
  `el0Read_none`, so the user view's memory is empty and a launch record's `stored` bytes are its
  content; at any PC, in particular the image's ELF entry `pcL cardOff entryOff`, the Linux
  launch admits it (`launchRegs_sAt`, `resumeBase_sAt`).
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open IsaWitness.Release.Export
open CertiFFI.Generic.Card.LessThanBit

/-- The witness state. -/
abbrev stR : State := LtbSealWitnessR2.stS

/-- The wrapped load base for a card at VA `0x80`: `0x80 - cardOff mod 2^64`. -/
def lbW (cardOff : Nat) : BitVec 64 := 0x80#64 - BitVec.ofNat 64 cardOff

/-- The seal record's saved LR at VA `8` (the witness state's). -/
abbrev sealLRW : BitVec 64 := LtbSealWitnessR2.sealLR

/-- The state's saved LR is the image's seal marker at `lbW cardOff`. -/
abbrev SealAt (cardOff sealOff : Nat) : Prop := addr (lbW cardOff) sealOff = sealLRW

section Img
variable (cardOff : Nat)

/-- The witness's EL0 ID view (the deployment's `F₀`). -/
def F0W : ArmFull.Feature → Bool := featureAt stR.regs

/-- The lessThanBit card in the image: entry offset `cardOff`, 140 bytes. -/
def imgR : Image := ⟨cardOff, 140, codeBytes⟩

theorem el_stR : stR.regs.PSTATE.EL = 0#2 := LtbSealWitnessR2.el

theorem pc_stR : (userRegs stR).pc = 0x80#64 := by
  simp only [userRegs, LtbSealWitnessR2.el]; exact LtbSealWitnessR2.pc

private theorem addr_ofNat (m k : Nat) :
    addr (BitVec.ofNat 64 m) k = BitVec.ofNat 64 (m + k) := by
  unfold addr; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem base_80 : lbW cardOff + BitVec.ofNat 64 cardOff = 0x80#64 := by
  unfold lbW; exact BitVec.sub_add_cancel _ _

private theorem start_80 : (imgR cardOff).start (lbW cardOff) = BitVec.ofNat 64 0x80 := by
  show addr (lbW cardOff) cardOff = _; unfold addr; rw [base_80 cardOff]

private theorem pageByte_all :
    (List.range 140).all
      (fun k => LtbSealWitnessR2.pageByte (0x80 + k) == codeBytes.getD k 0) = true := by
  decide +kernel

private theorem pageByte_code (k : Nat) (hk : k < 140) :
    LtbSealWitnessR2.pageByte (0x80 + k) = codeBytes.getD k 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp pageByte_all k (List.mem_range.mpr hk))

private theorem view_eq : OSWitness.Standard.abiView (userSide stR) = SvebAbiView.abiView stR :=
  OSWitness.Standard.abiView_userSide _ LtbSealWitnessR2.el

private theorem witness_mem (n : Nat) (hn : n < 0x180) :
    (SvebAbiView.abiView stR).mem (BitVec.ofNat 64 n) = some (LtbSealWitnessR2.pageByte n) :=
  (LtbSealWitnessR2.readByte n hn).1

private theorem witness_exec (n : Nat) (hn : n < 0x180) :
    (SvebAbiView.abiView stR).exec (BitVec.ofNat 64 n) = true := by
  rw [SvebAbiView.abiView_exec]; exact (LtbSealWitnessR2.readByte n hn).2

/-- The page's bytes `[m, m + n)` as a little-endian number. -/
private def pageNatR (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (LtbSealWitnessR2.pageByte m).toNat + 256 * pageNatR (m + 1) n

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

/-- **The user-side entry facts at `stR`**, at the claims' base `lbW cardOff + cardOff` and
`lb = lbW cardOff`, image `imgR cardOff`. -/
theorem cardEntryU_stR :
    CardEntryU sealLRW 0 0 0 sealLRW 0 0 0 (lbW cardOff + BitVec.ofNat 64 cardOff)
      0#64 0#64 0#64 (lbW cardOff) (imgR cardOff) (userSide stR) where
  pc := by
    rw [base_80 cardOff, view_eq, SvebAbiView.abiView_pc _ LtbSealWitnessR2.el]
    exact LtbSealWitnessR2.pc
  x0 := by rw [view_eq]; exact LtbSealWitnessR2.x0
  x1 := by rw [view_eq]; exact LtbSealWitnessR2.x1
  x30 := by rw [view_eq]; exact LtbSealWitnessR2.x30
  retOut := by rw [base_80 cardOff]; decide
  retLine := by
    rw [base_80 cardOff]
    rintro ⟨k, hk, h⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  retLow := by decide
  code := by
    rw [view_eq]
    refine ⟨rfl, fun k hk => ?_⟩
    have hk' : k < 140 := hk
    have e : addr ((imgR cardOff).start (lbW cardOff)) k = BitVec.ofNat 64 (0x80 + k) := by
      rw [start_80, addr_ofNat]
    rw [e]
    refine ⟨?_, witness_exec _ (by omega)⟩
    rw [witness_mem _ (by omega), pageByte_code k hk']
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (show k < codeBytes.length from hk)]
    rfl
  codeIs := rfl
  start := by rw [start_80, base_80 cardOff]
  objA := by rw [view_eq]; exact obj
  objB := by rw [view_eq]; exact obj
  boundA := by decide
  boundB := by decide
  boundBase := by rw [base_80 cardOff]; decide
  align := by rw [base_80 cardOff]; decide
  btype := by
    show (OSWitness.Machine.userRegs stR).btype = 0#2
    simp [OSWitness.Machine.userRegs, LtbSealWitnessR2.el, LtbSealWitnessR2.btype]
  il := by
    show (OSWitness.Machine.userRegs stR).il = 0#1
    simp [OSWitness.Machine.userRegs, LtbSealWitnessR2.el, LtbSealWitnessR2.il]

end Img

/-- **The seal marker at `stR`**: the chain `[0]` from `x29 = 0`; the saved-LR slot (VA 8) holds
`lbW cardOff + sealOff`. -/
theorem sealed_stR {cardOff sealOff : Nat} (h : SealAt cardOff sealOff) :
    Sealed (lbW cardOff) sealOff (userSide stR) := by
  unfold Sealed; rw [view_eq]
  have h29 : stR.regs.gpr[29] = 0#64 := by decide +kernel
  refine ⟨[0#64], congrArg some h29.symm, fun i _ _ _ h => by simp at h, 0#64, rfl, ?_⟩
  rw [h]
  exact obj 0 (by omega)

private theorem objVA (p i : Nat) (_hp : p + 40 < 2 ^ 64) (_hi : i < 32) :
    BitVec.ofNat 64 p + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (p + 8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

section Img2
variable (cardOff : Nat)

/-- **The system-side entry facts at `stR`.** -/
theorem cardEntryS_stR : CardEntryS (lbW cardOff + BitVec.ofNat 64 cardOff) 0#64 0#64 stR := by
  rw [base_80 cardOff]
  exact {
    rdd := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.readDescDisjoint
    leafA := fun i hi _ => by
      rw [LtbSealWitnessR2.seeReset_stS, objVA 0 i (by omega) hi]
      exact LtbSealWitnessR2.normalLeaf _ (by omega)
    leafB := fun i hi _ => by
      rw [LtbSealWitnessR2.seeReset_stS, objVA 0 i (by omega) hi]
      exact LtbSealWitnessR2.normalLeaf _ (by omega)
    walks := by
      rw [LtbSealWitnessR2.seeReset_stS]
      intro j _ c hc
      exact LtbSealWitnessR2.readsBacked _ c hc _
    host := by
      rw [LtbSealWitnessR2.seeReset_stS]; unfold HostCfg
      exact ⟨LtbSealWitnessR2.regime, LtbSealWitnessR2.tge, LtbSealWitnessR2.irq⟩
    chip := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.chip
    os := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.maintained
    feat := ⟨by decide +kernel, by decide +kernel⟩
    run := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.entryRun
    cfgScope := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.cfgScope
    emu := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.emu
    user := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.userP
    cfg0 := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.cfg0
    btypeNext := by rw [LtbSealWitnessR2.seeReset_stS]; exact LtbSealWitnessR2.btypeNext
    featOff := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    tlb := by decide +kernel
    a64 := by intro h; cases h }

private theorem codeVA (j : Nat) (_hj : j < 140) :
    0x80#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x80 + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **Residency at `stR`**: every byte of `Fc` reads at EL0, every code byte fetches. -/
theorem residentX_stR : ResidentX (lbW cardOff + BitVec.ofNat 64 cardOff) 0#64 0#64 stR := by
  rw [base_80 cardOff]
  refine ⟨?_, fun j hj => ?_⟩
  · rintro va (⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · rw [codeVA j hj, (LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
  · rw [codeVA j hj]; exact (LtbSealWitnessR2.readByte _ (by omega)).2

end Img2

private theorem userMem (n : Nat) (hn : n < 0x180) :
    (userSide stR).mem (BitVec.ofNat 64 n) = some (LtbSealWitnessR2.pageByte n) :=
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

theorem btype_stR : stR.regs.PSTATE.BTYPE = 0#2 := LtbSealWitnessR2.btype
theorem dit_stR : stR.regs.PSTATE.DIT = 0#1 := LtbSealWitnessR2.dit
theorem ssbs_stR : stR.regs.PSTATE.SSBS = 1#1 := LtbSealWitnessR2.ssbs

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

private theorem readfree (pc va : BitVec 64) :
    el0ReadByte? (sAt pc) va = el0ReadByte? (sAt 0#64) va := by
  unfold sAt regsL; rfl

/-- **The user memory at `sAt pc` is empty** (by evaluation: no EL0 translation configuration). -/
theorem el0Read_none (pc va : BitVec 64) : el0ReadByte? (sAt pc) va = none := by
  rw [readfree]; exact (rfl : el0ReadByte? (sAt 0#64) va = none)

end Empty

theorem el_sAt (pc : BitVec 64) : (sAt pc).regs.PSTATE.EL = 0#2 := rfl

theorem pc_sAt (pc : BitVec 64) : (sAt pc).regs._PC = pc := rfl

/-- The user view at `sAt pc` has no memory. -/
theorem userMem_sAt (pc va : BitVec 64) : (userSide (sAt pc)).mem va = none :=
  el0Read_none pc va

/-- The user registers at `sAt pc` are those at `sAt 0` with PC `pc`. -/
private theorem userRegs_sAt (pc : BitVec 64) :
    userRegs (sAt pc) = { userRegs (sAt 0#64) with pc := pc } := rfl

theorem launchRegs_sAt (pc : BitVec 64) :
    OSWitness.Linux.LaunchRegs (userRegs (sAt pc))
      (OSWitness.Standard.V1LaunchK.launchAuxv (userRegs (sAt pc)).pc) := by
  have h0 : OSWitness.Linux.LaunchRegs (userRegs (sAt 0#64))
      (OSWitness.Standard.V1LaunchK.launchAuxv (userRegs (sAt 0#64)).pc) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ => OSWitness.Standard.V1LaunchK.launchAuxv_entry _⟩
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, -⟩ := h0
  rw [userRegs_sAt]
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l,
    fun _ => OSWitness.Standard.V1LaunchK.launchAuxv_entry _⟩

theorem resumeBase_sAt (pc : BitVec 64) : ResumeBase (sAt pc) := ⟨rfl, rfl, rfl⟩

/-- The image's ELF entry at `lbW cardOff` (entry offset `entryOff`). -/
def pcL (cardOff entryOff : Nat) : BitVec 64 := lbW cardOff + BitVec.ofNat 64 entryOff

/-- The launch state at the ELF entry. -/
abbrev sL (cardOff entryOff : Nat) : State := sAt (pcL cardOff entryOff)

theorem pc_sL (cardOff entryOff : Nat) :
    (userRegs (sL cardOff entryOff)).pc = pcL cardOff entryOff := rfl

end CertiFFI.Generic.Card.LessThanBit.WitnessR
