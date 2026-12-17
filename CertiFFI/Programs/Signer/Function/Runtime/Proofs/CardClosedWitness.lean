/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.ImageStoredSigner
public import CertiFFI.Generic.Card.LessThanBit.Witness
public import IsaWitness.Release.Export.LtbSealWitnessRChip
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.View
public import CertiFFI.Generic.Card.WitnessType
/-!
# CertiFFI.Programs.Signer.Runtime.CardClosedWitness

The A2 witness (Doug D2100) for the two concrete lessThanBit claims of `CardClosed`
(`card_v1C'_signer`, `card_v1C_launched_closed`): their hypotheses `TrustV` / `TrustVL` at the
claims' own instance (`D := signerD r …`, `F := SignerFootprint r`, base `r.base + 0x1a5240`,
`lb = r.base`, seal offset `0x12e91c`) hold at one concrete record `rA` with the execution set
`E := {runR, runL}`, and their guards are exercised.

* `runR`: the launch of `LtbSealWitnessR.stS` (every GPR 0), which is a card entry: `CardEntryU`
  and `Sealed rA.base 0x12e91c` hold there (`entryR`), with `LinuxQuiet`, `RseqCsIsolated`,
  `CardEntryS` and `ResidentX`.
* `runL`: an ELF launch at `rA.base + entryOff` from a state with no EL0 mapping, whose kernel
  record stores the signer image at `rA.base` (`imageAtLaunch_L`): the launch pin is met there.

`card_v1C'_signer_witness` is the spec-v2 witness of `card_v1C'_signer` at the gate's generated
type (`phasec_witness_type%`): the claim's own conclusion clauses come from `card_v1C'P` at a
`TrustVP` whose per-view fact `LA` pins the 0-step launch view. `card_v1C_launched_closed_witness`
is the same for `card_v1C_launched_closed` (un-nested `CardLtbV1Launched`, Doug D2118): the launch
pin's clauses at `runL`, the card body's at `runR`, per-view fact `LAL` (pin and `LA`). Only the two
witness theorems are public (C-split: a Proofs module declares no non-private def).

LABEL: formal non-vacuity at a model-admitted wrapped (kernel-half) load base
(`rA.base = 0x80 - 0x1a5240 mod 2^64`; `LaunchRecord.base` and the launch PC are unconstrained);
degenerate (objects A and B alias at VA 0, the seal frame record is at VA 0, `ret = 0`);
`rA.fa` allows every call; the card entry and the launch pin are exercised in DIFFERENT runs
(`runR`: entry at a non-ELF launch PC; `runL`: ELF launch with an empty user map); no model
run is exhibited that launches the signer image and reaches the card (requires executing the
signer's real startup); `runL`'s launch PC is in the kernel half (`0xfffffffffff88f80`);
per-step OwnStep clause unexercised (0 executed steps), by ruling D2106;
realistic executed witness pending (D2100 B).
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Runtime.A2W
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open IsaWitness.Release.Export
open CertiFFI.Generic.Card.LessThanBit
open CertiFFI.Generic.Abi (imageStored)

/-! ## The record and the image -/

/-- The entry state of `runR`. -/
private abbrev sR : State := LtbSealWitnessR.stS

/-- The record: load base `lbR` (wrapped), rseq area `0x140` (on the witness page). -/
private def rA : LaunchRecord where
  vvar := 0x7fff00000000#64
  vdso := 0x7fff00004000#64
  fa := fun _ _ _ => .allow
  base := LtbSealWitnessR.lbR
  stackLo := 0x7fffeffff000#64
  stackHi := 0x7ffff0000000#64
  rseqArea := 0x140#64
  main := 0
  tidOf := id

/-- The lessThanBit card in the signer image: entry offset `0x1a5240`, 140 bytes. -/
private def imgL : Image := ⟨0x1a5240, 140, codeBytes⟩

private theorem addr_ofNat (m k : Nat) :
    addr (BitVec.ofNat 64 m) k = BitVec.ofNat 64 (m + k) := by
  unfold addr; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem start_80 : imgL.start rA.base = BitVec.ofNat 64 0x80 := by
  show addr LtbSealWitnessR.lbR 0x1a5240 = _; unfold addr; decide

private theorem base_80 : rA.base + 0x1a5240#64 = 0x80#64 := LtbSealWitnessR.lbR_card

/-! ## The card entry at `sR` -/

private theorem pageByte_all :
    (List.range 140).all
      (fun k => LtbSealWitnessR.pageByte (0x80 + k) == codeBytes.getD k 0) = true := by
  decide +kernel

private theorem pageByte_code (k : Nat) (hk : k < 140) :
    LtbSealWitnessR.pageByte (0x80 + k) = codeBytes.getD k 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp pageByte_all k (List.mem_range.mpr hk))

private theorem view_eq : OSWitness.Standard.abiView (userSide sR) = SvebAbiView.abiView sR :=
  OSWitness.Standard.abiView_userSide _ LtbSealWitnessR.el

private theorem witness_mem (n : Nat) (hn : n < 0x180) :
    (SvebAbiView.abiView sR).mem (BitVec.ofNat 64 n) = some (LtbSealWitnessR.pageByte n) :=
  (LtbSealWitnessR.readByte n hn).1

private theorem witness_exec (n : Nat) (hn : n < 0x180) :
    (SvebAbiView.abiView sR).exec (BitVec.ofNat 64 n) = true := by
  rw [SvebAbiView.abiView_exec]; exact (LtbSealWitnessR.readByte n hn).2

/-- The page's bytes `[m, m + n)` as a little-endian number. -/
private def pageNatR (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (LtbSealWitnessR.pageByte m).toNat + 256 * pageNatR (m + 1) n

private theorem readLE_page : ∀ (n m : Nat), m + n ≤ 0x180 →
    readLE (SvebAbiView.abiView sR) (BitVec.ofNat 64 m) n = some (pageNatR m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_page n (m + 1) (by omega)
    simp [readLE, witness_mem m (by omega), addr_ofNat, ih, pageNatR]

/-- The object at VA 0: limb 0 is the seal record's saved LR, the others are 0. -/
private theorem obj : ∀ i < 4, read64 (SvebAbiView.abiView sR)
    (addr (BitVec.ofNat 64 0) (8 + 8 * i)) =
      some ([LtbSealWitnessR.sealLR, 0#64, 0#64, 0#64].getD i 0) := by
  intro i hi
  unfold read64
  rw [addr_ofNat, readLE_page 8 _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **The user-side entry facts at `sR`**, at the claims' base `rA.base + 0x1a5240` and
`lb = rA.base`, image `imgL`. -/
private theorem cardEntryU_R :
    CardEntryU LtbSealWitnessR.sealLR 0 0 0 LtbSealWitnessR.sealLR 0 0 0 (rA.base + 0x1a5240#64)
      0#64 0#64 0#64 rA.base imgL (userSide sR) where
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
    have e : addr (imgL.start rA.base) k = BitVec.ofNat 64 (0x80 + k) := by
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
    show (OSWitness.Machine.userRegs sR).btype = 0#2
    simp [OSWitness.Machine.userRegs, LtbSealWitnessR.el, LtbSealWitnessR.btype]
  il := by
    show (OSWitness.Machine.userRegs sR).il = 0#1
    simp [OSWitness.Machine.userRegs, LtbSealWitnessR.el, LtbSealWitnessR.il]

/-- **The seal marker at `sR`**: the chain `[0]` from `x29 = 0`; the saved-LR slot (VA 8) holds
`rA.base + 0x12e91c`. -/
private theorem sealed_R : Sealed rA.base 0x12e91c (userSide sR) := by
  unfold Sealed; rw [view_eq]
  have h29 : sR.regs.gpr[29] = 0#64 := by decide +kernel
  refine ⟨[0#64], congrArg some h29.symm, fun i _ _ _ h => by simp at h, 0#64, rfl, ?_⟩
  rw [show addr rA.base 0x12e91c = LtbSealWitnessR.sealLR by
    show addr LtbSealWitnessR.lbR 0x12e91c = _; unfold addr; decide]
  exact obj 0 (by omega)

private theorem objVA (p i : Nat) (_hp : p + 40 < 2 ^ 64) (_hi : i < 32) :
    BitVec.ofNat 64 p + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (p + 8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

/-- **The system-side entry facts at `sR`.** -/
private theorem cardEntryS_R : CardEntryS (rA.base + 0x1a5240#64) 0#64 0#64 sR := by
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

/-- **Residency at `sR`**: every byte of `Fc` reads at EL0, every code byte fetches. -/
private theorem residentX_R : ResidentX (rA.base + 0x1a5240#64) 0#64 0#64 sR := by
  rw [base_80]
  refine ⟨?_, fun j hj => ?_⟩
  · rintro va (⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · rw [codeVA j hj, (LtbSealWitnessR.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (LtbSealWitnessR.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (LtbSealWitnessR.readByte _ (by omega)).1]; rfl
  · rw [codeVA j hj]; exact (LtbSealWitnessR.readByte _ (by omega)).2

/-! ## The launch records' stack page -/

/-- `va` is in the record's stack reservation (one page). -/
private def InStack (va : OSWitness.Machine.VA) : Prop :=
  rA.stackLo.toNat ≤ va.toNat ∧ va.toNat < rA.stackHi.toNat

private instance (va : OSWitness.Machine.VA) : Decidable (InStack va) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `k` with the record's stack page recorded as stack growth area (private anonymous read-write),
as `execve` leaves it (`LaunchK`'s last clause). -/
private def withStack (k : OSWitness.Linux.LinuxK) : OSWitness.Linux.LinuxK :=
  { k with
    stackReserve := InStack
    regions := fun va => if InStack va then some ⟨OSWitness.Linux.dataPerms, .anon⟩
      else k.regions va }

private theorem launchK_withStack {k : OSWitness.Linux.LinuxK} {tid : Nat}
    (h : OSWitness.Linux.LaunchK k tid) : OSWitness.Linux.LaunchK (withStack k) tid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun va hv => ite_eq_left hv⟩

/-! ## `runR`: the launch at `sR` -/

/-- The launch kernel record of `runR`: `launchKFor sR tid` with thread `tid`'s rseq area
registered at `rA.rseqArea` (length 32, arm64 `RSEQ_SIG`) and the stack page. -/
private abbrev kR (tid : Nat) : OSWitness.Linux.LinuxK :=
  withStack { V1LaunchK.launchKFor sR tid with
    rseqReg := fun t => if t = tid then some (rA.rseqArea, 32, 0xd428bc00#32) else none }

private theorem kR_rseq (tid : Nat) (a : OSWitness.Machine.VA × Nat × BitVec 32)
    (h : (kR tid).rseqReg tid = some a) : a.1 = rA.rseqArea := by
  change (if tid = tid then some (rA.rseqArea, 32, 0xd428bc00#32) else none) = some a at h
  simp only [ite_true, Option.some.injEq] at h; rw [← h]

private theorem userMem (n : Nat) (hn : n < 0x180) :
    (userSide sR).mem (BitVec.ofNat 64 n) = some (LtbSealWitnessR.pageByte n) :=
  (congrFun (congrArg View.mem view_eq) _).trans (witness_mem n hn)

private theorem inc1 (m : Nat) :
    BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem readLE_user : ∀ (n m : Nat), m + n ≤ 0x180 →
    OSWitness.Linux.readLE (userSide sR).mem (BitVec.ofNat 64 m) n = some (pageNatR m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_user n (m + 1) (by omega)
    simp [OSWitness.Linux.readLE, userMem m (by omega), inc1 m, ih, pageNatR]

private theorem content_kR (tid : Nat) :
    OSWitness.Linux.space.content (kR tid) (userSide sR) = (userSide sR).mem := by
  funext va
  show ((userSide sR).mem va <|> none) = _
  cases (userSide sR).mem va <;> rfl

private theorem rseqCs_zero :
    OSWitness.Linux.readLE (userSide sR).mem (rA.rseqArea + 8#64) 8 = some 0 := by
  rw [show rA.rseqArea + 8#64 = BitVec.ofNat 64 0x148 from rfl, readLE_user 8 0x148 (by omega)]
  exact congrArg some (by decide +kernel)

/-- `LinuxQuiet` at `kR` for the signer footprint: `SignerFootprint rA` excludes the rseq kernel
fields of `rA.rseqArea`, which is `kR`'s registration. -/
private theorem linuxQuiet_kR (tid : Nat) :
    LinuxQuiet tid (SignerFootprint rA) (kR tid) (userSide sR) where
  handled := fun _ h => (h rfl).elim
  single := rfl
  rseq := fun a h => by
    rw [kR_rseq tid a h, content_kR]
    exact ⟨rseqCs_zero, fun va hF => hF.2.2⟩
  low := fun a h i hi => by
    rw [kR_rseq tid a h]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  lazy := fun _ _ h => h

private theorem rseqIso_kR (tid : Nat) : RseqCsIsolated tid (kR tid) := fun a h i hi => by
  rw [kR_rseq tid a h]
  have hreg : ∀ va, ¬ InStack va → (kR tid).regions va = some V1LaunchK.fullRegion :=
    fun va hv => ite_eq_right hv
  refine ⟨fun ⟨r, hr, hb, _⟩ => ?_, fun h => h, fun _ _ h => by cases h⟩
  rw [hreg _ ?_] at hr
  · cases hr
    rcases hb with hb | ⟨_, hb⟩ <;> cases hb
  · unfold InStack; simp only [rA, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem launchRegs_R :
    OSWitness.Linux.LaunchRegs (userRegs sR) (V1LaunchK.launchAuxv (userRegs sR).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => V1LaunchK.launchAuxv_entry _⟩

private theorem resumeBase_R : ResumeBase sR := by unfold ResumeBase; decide +kernel

private theorem launch_R (tid : Nat) : rA.os.launch.init sR (kR tid) tid :=
  ⟨launchRegs_R, launchK_withStack (V1LaunchK.launchKFor_launchK _ _), resumeBase_R,
    LtbSealWitnessR.btype,
    LtbSealWitnessR.dit, LtbSealWitnessR.ssbs, rfl⟩

/-- The run that launches thread `main` at `sR` and stops there (0 executed steps). -/
private abbrev runR : RealRun := V1LaunchView.launchRun rA.os sR (kR (rA.tidOf rA.main)) rA.main

/-! ## `runL`: an ELF launch with the signer image stored -/

/-- The launch registers: every GPR, vector and FP control/status register 0, `SP_EL0 = 0`, PC
`pc`, EL0, AArch64, `SSBS = 1`. -/
private def regsL (pc : BitVec 64) : ArmFull.Regs :=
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
private def sAt (pc : BitVec 64) : State := { (default : State) with regs := regsL pc }

/-- The launch state of `runL`: PC at the signer's ELF entry `rA.base + entryOff`. -/
private abbrev sL : State := sAt (rA.base + BitVec.ofNat 64 SignerImage.entryOff)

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
private theorem el0Read_none (pc va : BitVec 64) : el0ReadByte? (sAt pc) va = none := by
  unfold el0ReadByte?; rw [cfgAt_none]; rfl

end Empty

/-- The launch kernel record of `runL`: the image's file bytes are stored aside at `rA.base`. -/
private abbrev kL (tid : Nat) : OSWitness.Linux.LinuxK :=
  withStack { V1LaunchK.launchKFor sL tid with
    stored := imageStored hexByteAt rA.base SignerImage.segments }

private theorem elL : sL.regs.PSTATE.EL = 0#2 := rfl

private theorem launchRegs_L :
    OSWitness.Linux.LaunchRegs (userRegs sL) (V1LaunchK.launchAuxv (userRegs sL).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => V1LaunchK.launchAuxv_entry _⟩

private theorem resumeBase_L : ResumeBase sL := by unfold ResumeBase; decide +kernel

private theorem launch_L (tid : Nat) : rA.os.launch.init sL (kL tid) tid :=
  ⟨launchRegs_L, launchK_withStack (V1LaunchK.launchKFor_launchK _ _), resumeBase_L, rfl, rfl, rfl,
    rfl⟩

/-- The run that launches thread `main` at `sL` and stops there. -/
private abbrev runL : RealRun := V1LaunchView.launchRun rA.os sL (kL (rA.tidOf rA.main)) rA.main

set_option maxRecDepth 20000 in
private theorem content_L (tid : Nat) (va : OSWitness.Machine.VA) :
    OSWitness.Standard.Call.callContent rA.os (.running (kL tid) sL) va =
      imageStored hexByteAt rA.base SignerImage.segments va := by
  show ((userSide sL).mem va <|> (kL tid).stored va) = _
  rw [show (userSide sL).mem va = none from el0Read_none _ va]
  rfl

/-- **The launch pin's image at `runL`**: the signer's file bytes and zero tails at `rA.base`, and
the launch PC at the ELF entry. -/
private theorem imageAtLaunch_L (tid : Nat) : ImageAtLaunch rA (kL tid) sL :=
  ⟨fun _ hs _ hj => by rw [content_L]; exact signer_imageStored_file _ hs hj,
   fun _ hs _ hf hj => by rw [content_L]; exact signer_imageStored_tail _ hs hf hj,
   rfl⟩

/-! ## `TrustV` / `TrustVL` at `E := {runR, runL}` -/

/-- The deployment's executions. -/
private def EA (x : RealRun) : Prop := x = runR ∨ x = runL

private theorem body_R (D : DeploymentConstraints rA.os) :
    TrustVBody rA.vvar rA.vdso rA.fa Rat D rA.tidOf rA.main (SignerFootprint rA)
      (rA.base + 0x1a5240#64) rA.base imgL 0x12e91c runR [] [kR (rA.tidOf rA.main)] := by
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret h0 _ hU _
  obtain ⟨rfl, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  have hpa : pa = 0#64 := hU.x0.symm.trans cardEntryU_R.x0
  have hpb : pb = 0#64 := hU.x1.symm.trans cardEntryU_R.x1
  subst hpa hpb
  refine ⟨fun k hk => ?_, fun i s _ hs _ => ?_, fun _ _ _ _ _ _ _ _ hy => by simp at hy⟩
  · cases hk; exact ⟨linuxQuiet_kR _, rseqIso_kR _⟩
  · obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os hs
    exact ⟨cardEntryS_R, residentX_R⟩

private theorem pcL_ne : ¬ sL.regs._PC = rA.base + 0x1a5240#64 := by decide

private theorem body_L (D : DeploymentConstraints rA.os) :
    TrustVBody rA.vvar rA.vdso rA.fa Rat D rA.tidOf rA.main (SignerFootprint rA)
      (rA.base + 0x1a5240#64) rA.base imgL 0x12e91c runL [] [kL (rA.tidOf rA.main)] := by
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret h0 _ hU _
  obtain ⟨rfl, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  have hpc := hU.pc
  rw [OSWitness.Standard.abiView_userSide _ elL, SvebAbiView.abiView_pc _ elL] at hpc
  exact (pcL_ne hpc).elim

/-- **`TrustV` at the claims' instance** (`card_v1C'_signer`'s hypothesis), with
`D := signerD rA … EA`. -/
private theorem trustV_A2 (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) :
    TrustV rA.vvar rA.vdso rA.fa Rat (signerD rA path fp F₀ EA) rA.tidOf rA.main
      (SignerFootprint rA) (rA.base + 0x1a5240#64) rA.base imgL 0x12e91c := by
  rintro x (rfl | rfl)
  · exact ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_R _),
      body_R _⟩
  · exact ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _),
      body_L _⟩

private theorem pcR_ne :
    ¬ (OSWitness.Standard.Call.callProj rA.os (.running (kR (rA.tidOf rA.main)) sR)).pc =
      rA.base + BitVec.ofNat 64 SignerImage.entryOff := by
  show ¬ (userRegs sR).pc = _
  simp only [userRegs, LtbSealWitnessR.el]
  decide

/-- **`TrustVL` at the claims' instance** (`card_v1C_launched_closed`'s hypothesis): the launch pin
`ImageAtLaunch rA` at `entryPC = rA.base + entryOff`. -/
private theorem trustVL_A2 (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) :
    TrustVL rA.vvar rA.vdso rA.fa Rat (signerD rA path fp F₀ EA) rA.tidOf rA.main
      (SignerFootprint rA) (rA.base + 0x1a5240#64) rA.base imgL 0x12e91c
      (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) := by
  rintro x (rfl | rfl)
  · refine ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_R _),
      fun s0 h0 hpc => ?_, body_R _⟩
    obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
    exact (pcR_ne hpc).elim
  · refine ⟨_, [], [_], V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _),
      fun s0 h0 _ => ?_, body_L _⟩
    obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
    exact imageAtLaunch_L _

/-! ## The exercised guards -/

/-- The launch auxv records `AT_BASE = 0` (static PIE), so `LaunchRegs`' `AT_ENTRY` clause is
live. -/
private theorem atBase_R (tid : Nat) : (7, 0#64) ∈ (kR tid).auxv := by
  show (7, 0#64) ∈ V1LaunchK.launchAuxv (userRegs sR).pc; decide +kernel

private theorem atBase_L (tid : Nat) : (7, 0#64) ∈ (kL tid).auxv := by
  show (7, 0#64) ∈ V1LaunchK.launchAuxv (userRegs sL).pc; decide +kernel

/-- The stack page is recorded at both launches. -/
private theorem stack_R (tid : Nat) : (kR tid).stackReserve rA.stackLo := by
  show InStack rA.stackLo; unfold InStack; decide

private theorem stack_L (tid : Nat) : (kL tid).stackReserve rA.stackLo := by
  show InStack rA.stackLo; unfold InStack; decide

private theorem prev_R : prevState runR rA.main [] 0 = some sR :=
  V1LaunchView.launchRun_prevState_zero _ _ _ _

private theorem prev_L : prevState runL rA.main [] 0 = some sL :=
  V1LaunchView.launchRun_prevState_zero _ _ _ _

/-- The launch pin's guard is met at `runL`: its launch PC is the ELF entry. -/
private theorem pin_L : (OSWitness.Standard.Call.callProj rA.os
    (.running (kL (rA.tidOf rA.main)) sL)).pc = rA.base + BitVec.ofNat 64 SignerImage.entryOff :=
  (imageAtLaunch_L _).2.2

/-! ## The spec-v2 witnesses (`phasec_witness_type%`, the C-claim gate's generated types) -/

section Witness
-- the SveV1Closed instances, as in `LessThanBitClose` (the claims' instance choice)
attribute [local instance] SveV1Closed.missingSysValid
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- The witness's `F₀`: the EL0 ID view of the witness state. -/
private abbrev F0A : ArmFull.Feature → Bool := IsaWitness.Std.featureAt sR.regs

/-- The witness deployment: `signerD rA [] (fun _ => []) F0A EA`. -/
private abbrev DA : DeploymentConstraints rA.os := signerD rA [] (fun _ => []) F0A EA

private theorem kR_reg (tid : Nat) :
    (kR tid).rseqReg tid = some (rA.rseqArea, 32, 0xd428bc00#32) := by
  change (if tid = tid then _ else _) = _; simp

private theorem small_fp (va : OSWitness.Machine.VA) (h : va.toNat < 0x140) :
    SignerFootprint rA va := by
  refine ⟨Nat.testBit_lt_two_pow (Nat.lt_trans h (by decide)), ?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [OSWitness.Linux.vvarLen, OSWitness.Linux.vvarPages, OSWitness.Linux.pageBytes] at hj
    change (0x7fff00000000#64 + BitVec.ofNat 64 j).toNat < 0x140 at h
    bv_omega
  · rintro ⟨b, hb, j, hj, rfl⟩
    simp only [OSWitness.Linux.linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    change (b.base + BitVec.ofNat 64 j).toNat < 0x140 at h
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      (simp only at h hj; rw [show rA.rseqArea = 0x140#64 from rfl] at h; bv_omega)

private theorem inFc_fp (va : OSWitness.Machine.VA)
    (h : InFc (rA.base + 0x1a5240#64) 0#64 0#64 va) :
    SignerFootprint rA va := by
  apply small_fp
  rcases h with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · rw [show rA.base + 0x1a5240#64 = 0x80#64 by decide]; bv_omega
  · bv_omega
  · bv_omega

/-- The claims' per-view fact for the witness: the 0-step launch view, with the launch auxv's
`AT_BASE` and the stack page. -/
private def LA (_x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
    (ks : List OSWitness.Linux.LinuxK) : Prop :=
  ys = [] ∧ ks = [k0] ∧ (7, 0#64) ∈ k0.auxv ∧ k0.stackReserve rA.stackLo

private theorem seqView_R :
    CertiFFI.Generic.Card.LessThanBit.SeqViewV1Data rA.os Rat DA rA.tidOf rA.main runR
      (kR (rA.tidOf rA.main)) [] [kR (rA.tidOf rA.main)] :=
  V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_R _)

private theorem seqView_L :
    CertiFFI.Generic.Card.LessThanBit.SeqViewV1Data rA.os Rat DA rA.tidOf rA.main runL
      (kL (rA.tidOf rA.main)) [] [kL (rA.tidOf rA.main)] :=
  V1LaunchView.launchRun_seqViewData rA.os Rat _ rA.tidOf (launch_L _)

private theorem trustVP_A2 : TrustVP rA.vvar rA.vdso rA.fa Rat DA rA.tidOf rA.main
    (SignerFootprint rA)
    (rA.base + 0x1a5240#64) rA.base imgL 0x12e91c LA := by
  rintro x (rfl | rfl)
  · exact ⟨_, [], [_], seqView_R, ⟨rfl, rfl, atBase_R _, stack_R _⟩, body_R _⟩
  · exact ⟨_, [], [_], seqView_L, ⟨rfl, rfl, atBase_L _, stack_L _⟩, body_L _⟩

set_option maxHeartbeats 4000000 in
theorem card_v1C'_signer_witness :
    phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C'_signer
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2→.2.1", "hTV→∃k0∃ys∃ks.2→.2.2",
      "concl→∃k0∃ys∃ks.1.2.2.2.2.1", "concl→∃k0∃ys∃ks.2→"]
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "concl→∃k0∃ys∃ks.1.2.2.2.2.1"] := by
  have hB := body_R DA 0 sR _ _ _ _ _ _ _ _ _ _ _ prev_R rfl cardEntryU_R sealed_R
  obtain ⟨k0, ys, ks, hV, ⟨rfl, rfl, hat, hstk⟩, hC⟩ :=
    card_v1C'P (I := SveV1Closed.I0)
      (hI := SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CanonDraws.canon_seeClean
        (I := SveV1Closed.I0) (hI := SveV1Closed.hI0))
      (hDraws := CanonDraws.canon_drawsSafe
        (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) Rat)
      (rA.base + 0x1a5240#64) rA.base imgL rfl 0x12e91c (signerFootprint_lowHalf rA) trustVP_A2
      runR (.inl rfl)
  obtain ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩,
    ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩ := id seqView_R
  obtain ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩ := id hV
  refine ⟨rA, [], fun _ => [], F0A, EA, imgL, trustV_A2 _ _ _,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, body_R _⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨runR, .inl rfl, _, [], [_], hV, hC⟩, ?_, ?_, ?_⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, atBase_R _, r13 (atBase_R _)⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩,
      body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, rA.stackLo, stack_R _, l10 _ (stack_R _)⟩,
      hi⟩⟩, hv⟩, body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, hB.1 _ rfl⟩, hB.2⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R,
      ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, rseqIso_kR _ _ (kR_reg _)⟩, hB.2⟩
  · exact ⟨runR, .inl rfl, _, [], [_], seqView_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, 0, by decide,
      rseqIso_kR _ _ (kR_reg _) 0 (by decide)⟩, hB.2⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, hat, q13 hat⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩, hC⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, rA.stackLo, hstk, m10 _ hstk⟩, hi'⟩⟩, hv'⟩,
      hC⟩
  · exact ⟨runR, .inl rfl, _, [], [_], hV, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp,
      hC 0 sR _ _ _ _ _ _ _ _ _ _ _ _ prev_R rfl rfl cardEntryU_R sealed_R inFc_fp⟩

/-- The launch pin on runR's view: vacuous (runR's launch PC is not the ELF entry). -/
private theorem pinV_R : LaunchPin rA.vvar rA.vdso rA.fa rA.main
    (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) runR
    (kR (rA.tidOf rA.main)) [] [kR (rA.tidOf rA.main)] := fun s0 h0 hpc => by
  obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  exact (pcR_ne hpc).elim

/-- The launch pin on runL's view: the signer image at the launch. -/
private theorem pinV_L : LaunchPin rA.vvar rA.vdso rA.fa rA.main
    (rA.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch rA) runL
    (kL (rA.tidOf rA.main)) [] [kL (rA.tidOf rA.main)] := fun s0 h0 _ => by
  obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState rA.os h0
  exact imageAtLaunch_L _

/-- runL's launch PC is the ELF entry, whatever the kernel record. -/
private theorem pinPc (k : OSWitness.Linux.LinuxK) :
    (OSWitness.Standard.Call.callProj rA.os (.running k sL)).pc =
      rA.base + BitVec.ofNat 64 SignerImage.entryOff :=
  (imageAtLaunch_L (rA.tidOf rA.main)).2.2

/-- The launched claims' per-view fact for the witness: the pin and `LA`. -/
private def LAL (x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
    (ks : List OSWitness.Linux.LinuxK) : Prop :=
  LaunchPin rA.vvar rA.vdso rA.fa rA.main (rA.base + BitVec.ofNat 64 SignerImage.entryOff)
    (ImageAtLaunch rA) x k0 ys ks ∧ LA x k0 ys ks

private theorem trustVPL_A2 : TrustVP rA.vvar rA.vdso rA.fa Rat DA rA.tidOf rA.main
    (SignerFootprint rA)
    (rA.base + 0x1a5240#64) rA.base imgL 0x12e91c LAL := by
  rintro x (rfl | rfl)
  · exact ⟨_, [], [_], seqView_R, ⟨pinV_R, rfl, rfl, atBase_R _, stack_R _⟩, body_R _⟩
  · exact ⟨_, [], [_], seqView_L, ⟨pinV_L, rfl, rfl, atBase_L _, stack_L _⟩, body_L _⟩

private theorem seg0_mem : (0x0, 0x11e130, 0x11e130, SignerImage.seg0) ∈ SignerImage.segments :=
  List.Mem.head _

private theorem seg2_mem : (0x441990, 0x1b120, 0x1b670, SignerImage.seg2) ∈ SignerImage.segments :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

set_option maxHeartbeats 4000000 in
theorem card_v1C_launched_closed_witness : phasec_witness_type%
    CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2",
      "concl→∃k0∃ys∃ks.1.2.2.2.2.1", "concl→∃k0∃ys∃ks.2.2→"]
    ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "concl→∃k0∃ys∃ks.1.2.2.2.2.1"] := by
  have hB := body_R DA 0 sR _ _ _ _ _ _ _ _ _ _ _ prev_R rfl cardEntryU_R sealed_R
  have hI := imageAtLaunch_L (rA.tidOf rA.main)
  obtain ⟨k0, ys, ks, hV, ⟨hpin, rfl, rfl, hat, hstk⟩, hC⟩ :=
    card_v1C'P (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CanonDraws.canon_seeClean (I := SveV1Closed.I0) (hI := SveV1Closed.hI0))
      (hDraws := CanonDraws.canon_drawsSafe (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) Rat)
      (rA.base + 0x1a5240#64) rA.base imgL rfl 0x12e91c (signerFootprint_lowHalf rA) trustVPL_A2
      runL (.inr rfl)
  obtain ⟨k1, ys1, ks1, hV1, ⟨hpin1, rfl, rfl, -, -⟩, hC1⟩ :=
    card_v1C'P (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) (inv := Words.invNoLs64) (real := Rat)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CanonDraws.canon_seeClean (I := SveV1Closed.I0) (hI := SveV1Closed.hI0))
      (hDraws := CanonDraws.canon_drawsSafe (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) Rat)
      (rA.base + 0x1a5240#64) rA.base imgL rfl 0x12e91c (signerFootprint_lowHalf rA) trustVPL_A2
      runR (.inl rfl)
  have hJ := hpin sL prev_L (pinPc k0)
  obtain ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩,
    ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩ := id seqView_R
  obtain ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩ := id hV
  refine ⟨rA, [], fun _ => [], F0A, EA, imgL, trustVL_A2 _ _ _,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, body_R _⟩, ?_, ?_,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, hI⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, ⟨_, seg0_mem, hI.1 _ seg0_mem⟩,
      hI.2⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, ⟨_, seg0_mem, 0, by decide,
      hI.1 _ seg0_mem 0 (by decide)⟩, hI.2⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, hI.1, ⟨_, seg2_mem,
      hI.2.1 _ seg2_mem⟩, hI.2.2⟩, body_L _⟩,
    ⟨runL, .inr rfl, _, [], [_], seqView_L, ⟨sL, prev_L, pin_L, hI.1, ⟨_, seg2_mem, 0x1b120,
      by decide, by decide, hI.2.1 _ seg2_mem 0x1b120 (by decide) (by decide)⟩, hI.2.2⟩, body_L _⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, hB⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, hB.1 _ rfl⟩, hB.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R,
      ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, rseqIso_kR _ _ (kR_reg _)⟩, hB.2⟩,
    ⟨runR, .inl rfl, _, [], [_], seqView_R, pinV_R, 0, sR, _, _, _, _, _, _, _, _, _, _, _, prev_R,
      rfl, cardEntryU_R, sealed_R, ⟨_, rfl, linuxQuiet_kR _, _, kR_reg _, 0, by decide,
      rseqIso_kR _ _ (kR_reg _) 0 (by decide)⟩, hB.2⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, hpin, hC⟩, ?_, ?_,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, hJ⟩, hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, ⟨_, seg0_mem, hJ.1 _ seg0_mem⟩, hJ.2⟩,
      hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, ⟨_, seg0_mem, 0, by decide,
      hJ.1 _ seg0_mem 0 (by decide)⟩, hJ.2⟩, hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, hJ.1, ⟨_, seg2_mem,
      hJ.2.1 _ seg2_mem⟩, hJ.2.2⟩, hC⟩,
    ⟨runL, .inr rfl, _, [], [_], hV, ⟨sL, prev_L, pinPc _, hJ.1, ⟨_, seg2_mem, 0x1b120,
      by decide, by decide, hJ.2.1 _ seg2_mem 0x1b120 (by decide) (by decide)⟩, hJ.2.2⟩, hC⟩,
    ⟨runR, .inl rfl, _, [], [_], hV1, hpin1, 0, sR, _, _, _, _, _, _, _, _, _, _, _, _, prev_R, rfl,
      rfl, cardEntryU_R, sealed_R, inFc_fp,
      hC1 0 sR _ _ _ _ _ _ _ _ _ _ _ _ prev_R rfl rfl cardEntryU_R sealed_R inFc_fp⟩⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, atBase_R _, r13 (atBase_R _)⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, hi⟩⟩, hv⟩,
      pinV_R, body_R _⟩
  · exact ⟨runR, .inl rfl, _, [], [_], ⟨⟨s, hs, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      r12, r13⟩, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, rA.stackLo, stack_R _, l10 _ (stack_R _)⟩,
      hi⟩⟩, hv⟩, pinV_R, body_R _⟩
  · exact ⟨runL, .inr rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, hat, q13 hat⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩, hi'⟩⟩, hv'⟩, hpin, hC⟩
  · exact ⟨runL, .inr rfl, _, [], [_], ⟨⟨s', hs', ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      q12, q13⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, rA.stackLo, hstk, m10 _ hstk⟩, hi'⟩⟩, hv'⟩,
      hpin, hC⟩

end Witness

end CertiFFI.Programs.Signer.Runtime.A2W
