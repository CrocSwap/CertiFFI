/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessRState
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessRSeal
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessRImage
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessRStart
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Chip
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.Equiv
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.View
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR.Launch
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR

The IsaWitness-level part of the A2 witness (Doug D2100; surge): the state facts the signer's
`CardClosedWitness` instantiates (C-card: only `CertiFFI.Card` modules import IsaWitness).

* `stR := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.stS`: the W11 witness page with the card's code at VA `0x80` and the
  seal frame record's saved LR `CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.sealLR` at VA `8`, every GPR 0, PC `0x80`.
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

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

section Img
variable (cardOff : Nat)

theorem el_stR : stR.regs.PSTATE.EL = 0#2 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.el

theorem pc_stR : (userRegs stR).pc = 0x80#64 := by
  simp only [userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.el]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pc

private theorem addr_ofNat (m k : Nat) :
    addr (BitVec.ofNat 64 m) k = BitVec.ofNat 64 (m + k) := by
  unfold addr; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem base_80 : lbW cardOff + BitVec.ofNat 64 cardOff = 0x80#64 := by
  unfold lbW; exact BitVec.sub_add_cancel _ _

private theorem start_80 : (imgR cardOff).start (lbW cardOff) = BitVec.ofNat 64 0x80 := by
  show addr (lbW cardOff) cardOff = _; unfold addr; rw [base_80 cardOff]

private theorem pageByte_all :
    (List.range 140).all
      (fun k => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pageByte (0x80 + k) == codeBytes.getD k 0) = true := by
  decide +kernel

private theorem pageByte_code (k : Nat) (hk : k < 140) :
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pageByte (0x80 + k) = codeBytes.getD k 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp pageByte_all k (List.mem_range.mpr hk))

private theorem view_eq : CertiFFI.Card.OS.Standard.abiView (userSide stR) = CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView stR :=
  CertiFFI.Card.OS.Standard.abiView_userSide _ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.el

private theorem witness_mem (n : Nat) (hn : n < 0x180) :
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView stR).mem (BitVec.ofNat 64 n) = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pageByte n) :=
  (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte n hn).1

private theorem witness_exec (n : Nat) (hn : n < 0x180) :
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView stR).exec (BitVec.ofNat 64 n) = true := by
  rw [CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_exec]; exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte n hn).2

/-- The page's bytes `[m, m + n)` as a little-endian number. -/
private def pageNatR (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pageByte m).toNat + 256 * pageNatR (m + 1) n

private theorem readLE_page : ∀ (n m : Nat), m + n ≤ 0x180 →
    readLE (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView stR) (BitVec.ofNat 64 m) n = some (pageNatR m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_page n (m + 1) (by omega)
    simp [readLE, witness_mem m (by omega), addr_ofNat, ih, pageNatR]

/-- The object at VA 0: limb 0 is the seal record's saved LR, the others are 0. -/
private theorem obj : ∀ i < 4, read64 (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView stR)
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
    rw [base_80 cardOff, view_eq, CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc _ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.el]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pc
  x0 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.x0
  x1 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.x1
  x30 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.x30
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
    simp [OSWitness.Machine.userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.btype]
  il := by
    show (OSWitness.Machine.userRegs stR).il = 0#1
    simp [OSWitness.Machine.userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.il]

end Img

/-- The launch witness has a self-link at zero. Its only reachable
frame record holds exactly the programmed saved LR. -/
theorem frame_stR :
    let v := CertiFFI.Card.OS.Standard.abiView (userSide stR)
    v.gpr 29 = 0#64 ∧ read64 v 0#64 = some 0#64 ∧
      read64 v (addr 0#64 8) = some sealLRW := by
  rw [view_eq]
  refine ⟨show stR.regs.gpr[29] = 0#64 by decide +kernel, ?_, obj 0 (by omega)⟩
  unfold read64
  rw [readLE_page 8 0 (by omega)]
  decide +kernel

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
    rdd := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readDescDisjoint
    leafA := fun i hi _ => by
      rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS, objVA 0 i (by omega) hi]
      exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.normalLeaf _ (by omega)
    leafB := fun i hi _ => by
      rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS, objVA 0 i (by omega) hi]
      exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.normalLeaf _ (by omega)
    walks := by
      rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]
      intro j _ c hc
      exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readsBacked _ c hc _
    host := by
      rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; unfold HostCfg
      exact ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.regime, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.tge, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.irq⟩
    chip := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.chip
    os := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.maintained
    feat := ⟨by decide +kernel, by decide +kernel⟩
    run := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.entryRun
    cfgScope := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.cfgScope
    emu := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.emu
    user := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.userP
    cfg0 := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.cfg0
    btypeNext := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.btypeNext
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
    · rw [codeVA j hj, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte _ (by omega)).1]; rfl
  · rw [codeVA j hj]; exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.readByte _ (by omega)).2

end Img2

private theorem userMem (n : Nat) (hn : n < 0x180) :
    (userSide stR).mem (BitVec.ofNat 64 n) = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.pageByte n) :=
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

theorem btype_stR : stR.regs.PSTATE.BTYPE = 0#2 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.btype
theorem dit_stR : stR.regs.PSTATE.DIT = 0#1 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.dit
theorem ssbs_stR : stR.regs.PSTATE.SSBS = 1#1 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.ssbs

theorem pc_sL (cardOff entryOff : Nat) :
    (userRegs (sL cardOff entryOff)).pc = pcL cardOff entryOff := rfl

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
