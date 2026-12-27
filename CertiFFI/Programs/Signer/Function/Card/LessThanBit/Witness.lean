/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessImage
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessPage
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessFootprint
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessStart
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Standard.V1LaunchView
public import OSWitness.Standard.V1ResumeView
public import CertiFFI.Card.CardFrame
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness

A5/W6 (non-vacuity of `TrustV`; surge). The witness is the concrete state
`IsaWitness.Release.Export.LtbSealWitness.stS`: the W11 witness with the card's code page and the
seal frame record's saved LR at VA `8`, at the Linux launch layout (every GPR 0, PC `0x80`,
SSBS 1). It is deliberately degenerate (`pa = pb = 0`, so both objects are the same bytes on the
code page, with limbs `sealLR, 0, 0, 0`): it exists to show the clauses are jointly satisfiable,
not to model a realistic call. Model-level, not Linux-realizable: the seal record and the objects
sit at VA `0..0x27`, below Linux's `mmap_min_addr` (burn-3 19:40Z, D-SEALMARK; runtime-arch
870c054). With `base = lb = 0x80`, `pa = pb = 0`, `ret = 0`, the launch example uses `execW tid`.
The separate example uses `kW tid` (thread `tid` with its rseq
area registered at `rseqW = 0x140`, burn-3 cond 3: the real branch of `RseqCsIsolated`) and the
footprint `FW = InFc 0x80 0 0` (so `Fc ⊆ F` holds trivially, `fc_sub`):

* `cardEntryU_stS` / `cardEntryS_stS` / `residentX_stS`: the entry facts and residency at `stS`;
* `sealed_stS`: `stS` is post-seal at any seal offset `sealOff` with `addr 0x80 sealOff = sealLR`
  (the program side decides it at its generated seal offset; no image literal here, Doug D2177):
  the one-record chain from `x29 = 0` has its saved LR `sealLR` at VA `8` (limb `a0` of object A);
* `linuxQuiet_kW` / `rseqIso_kW`: `LinuxQuiet` and `RseqCsIsolated` at `kW` with the area
  registered: `rseq_cs` (`[0x148, 0x150)`) reads `0`, is in the low half, lies in an anonymous
  read-write region (no vvar byte at any alias), with no sync location and no owner; the kernel fields
  `[0x140, 0x15c)` miss `FW`;
* `launch_stS`: the Linux launch admits `stS` with `execW tid`;
* `trustV_launch`: `TrustV`'s body, verbatim, holds for the run `runW` that starts at `stS` and
  stops there (`ys = []`, `ks = [execW]`, sve-v W6b), with every clause at its one view state;
* `trustV_of_executes` / `trustV_v1`: so `TrustV` itself holds for every deployment whose only
  execution is `runW` (reviewer-2 MED-A: `card_v1T`'s `hTV` is inhabited by
  `trustV_of_executes` for any `D` with that `Executes`). `trustV_v1` is the `v1Deploy` instance;
  it stays conditional on `v1Deploy`'s own obligations (`launchFootprints`, `maintains`, the chip
  and `agree`), which are taken as given;
* `ownStepW_stS` (reviewer-2 MED-2, burn-3 17:50Z): at `stS` with `kW`, a one-step env chain
  (`envChain_one`), `OwnStepW`'s predicate at its endpoint (`CardEntryS ∧ ResidentX ∧ ViewKept`;
  no `LinuxQuiet` since l6-b2 dd667bd), and the kernel's asynchronous-entry `Event` resuming at
  `stS` hold together. The `Event` takes the silent transition with the area registered: with
  `rseq_cs = 0` it names no critical section (`linuxRseq_critical_none`), so it keeps the user
  side (`silent_kW`).

Scope (reviewer-2 MED-B): no Sail cycle is evaluated. The run takes no own step, so `TrustV`'s
own-step clause is vacuous in `trustV_launch`. The resume part of `ownStepW_stS` shows only that
the Linux `Event` law for an asynchronous entry is satisfiable: its entry state is `t := stS`, an
EL0 state classified IRQ because its PC `0x80` sits at the IRQ vector offset, not the result of an
`EntryStep`. It does not show `OwnStep`'s resume arm (`EntryStep p t ∧ Event p t …`) realizable;
burn-3's 17:50Z ruling accepted the `Event`-level form for the freeze.
-/
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export

private theorem addr_ofNat (m k : Nat) :
    addr (BitVec.ofNat 64 m) k = BitVec.ofNat 64 (m + k) := by
  unfold addr; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem pageByte_all :
    (List.range 140).all
      (fun k => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pageByte (0x80 + k) == codeBytes.getD k 0) = true := by
  decide +kernel

private theorem pageByte_code (k : Nat) (hk : k < 140) :
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pageByte (0x80 + k) = codeBytes.getD k 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp pageByte_all k (List.mem_range.mpr hk))

private theorem view_eq : CertiFFI.Card.OS.Standard.abiView (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) =
    CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS :=
  CertiFFI.Card.OS.Standard.abiView_userSide _ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el

theorem witness_mem (n : Nat) (hn : n < 0x180) :
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem (BitVec.ofNat 64 n) =
      some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pageByte n) :=
  (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readByte n hn).1

theorem witness_exec (n : Nat) (hn : n < 0x180) :
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).exec (BitVec.ofNat 64 n) = true := by
  rw [CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_exec]; exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readByte n hn).2

private theorem readLE_page : ∀ (n m : Nat), m + n ≤ 0x180 →
    readLE (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) (BitVec.ofNat 64 m) n = some (pageNat m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_page n (m + 1) (by omega)
    simp [readLE, witness_mem m (by omega), addr_ofNat, ih, pageNat]

/-- The object at VA 0: limb 0 is the seal record's saved LR, the others are 0. -/
private theorem obj : ∀ i < 4, read64 (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS)
    (addr (BitVec.ofNat 64 0) (8 + 8 * i)) =
      some ([CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR, 0#64, 0#64, 0#64].getD i 0) := by
  intro i hi
  unfold read64
  rw [addr_ofNat, readLE_page 8 _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **The user-side entry facts at the witness.** -/
theorem cardEntryU_stS :
    CardEntryU CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR 0 0 0 0x80#64 0#64 0#64 0#64
      0x80#64 imgW
      (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) where
  pc := by rw [view_eq, CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc _ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pc
  x0 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.x0
  x1 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.x1
  x30 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.x30
  retOut := by decide
  retLine := by
    rintro ⟨k, hk, h⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  retLow := by decide
  code := by
    rw [view_eq]
    refine ⟨rfl, fun k hk => ?_⟩
    have hk' : k < 140 := hk
    have e : addr (imgW.start 0x80#64) k = BitVec.ofNat 64 (0x80 + k) := by
      show addr (addr (BitVec.ofNat 64 0x80) 0) k = _
      rw [addr_ofNat, addr_ofNat]
    rw [e]
    refine ⟨?_, witness_exec _ (by omega)⟩
    rw [witness_mem _ (by omega), pageByte_code k hk']
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (show k < codeBytes.length from hk)]
    rfl
  codeIs := rfl
  start := by show addr (BitVec.ofNat 64 0x80) 0 = _; rw [addr_ofNat]
  objA := by rw [view_eq]; exact obj
  objB := by rw [view_eq]; exact obj
  boundA := by decide
  boundB := by decide
  boundBase := by decide
  align := by decide
  btype := by
    show (OSWitness.Machine.userRegs CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).btype = 0#2
    simp [OSWitness.Machine.userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.btype]
  il := by
    show (OSWitness.Machine.userRegs CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).il = 0#1
    simp [OSWitness.Machine.userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.il]

private theorem objVA (p i : Nat) (_hp : p + 40 < 2 ^ 64) (_hi : i < 32) :
    BitVec.ofNat 64 p + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (p + 8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

/-- **The system-side entry facts at the witness.** -/
theorem cardEntryS_stS : CardEntryS 0x80#64 0#64 0#64 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS where
  rdd := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readDescDisjoint
  leafA := fun i hi _ => by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS, objVA 0 i (by omega) hi]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.normalLeaf _ (by omega)
  leafB := fun i hi _ => by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS, objVA 0 i (by omega) hi]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.normalLeaf _ (by omega)
  walks := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]
    intro j _ c hc
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readsBacked _ c hc _
  host := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; unfold HostCfg
    exact ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.regime, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.tge, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.irq⟩
  chip := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.chip
  os := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.maintained
  feat := ⟨by decide +kernel, by decide +kernel⟩
  run := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.entryRun
  cfgScope := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.cfgScope
  emu := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.emu
  user := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.userP
  cfg0 := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.cfg0
  btypeNext := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.btypeNext
  featOff := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  tlb := by decide +kernel
  a64 := by intro h; cases h

/-! ## Residency and the footprint -/

private theorem codeVA (j : Nat) (_hj : j < 140) :
    0x80#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x80 + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **Residency at the witness**: every byte of `Fc` reads at EL0, every code byte fetches. -/
theorem residentX_stS : ResidentX 0x80#64 0#64 0#64 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
  refine ⟨?_, fun j hj => ?_⟩
  · rintro va (⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · rw [codeVA j hj, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readByte _ (by omega)).1]; rfl
    · rw [objVA 0 i (by omega) hi, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readByte _ (by omega)).1]; rfl
  · rw [codeVA j hj]; exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.readByte _ (by omega)).2

theorem fc_sub : ∀ va, InFc 0x80#64 0#64 0#64 va → FW va := fun _ h => h

/-- **The seal marker at the witness, at the claims row's offset** (Doug A1, frame record): the
chain `[0]` from `x29 = 0`; the record's saved-LR slot is VA `8`, which holds
`sealLR` (also limb `a0` of object A), for any `sealOff` with `addr 0x80 sealOff = sealLR`. -/
theorem sealed_stS (sealOff : Nat) (hseal : addr 0x80#64 sealOff = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.sealLR) :
    Sealed 0x80#64 sealOff (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) := by
  unfold Sealed; rw [view_eq]
  have h29 : CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS.regs.gpr[29] = 0#64 := by decide +kernel
  refine ⟨[0#64], congrArg some h29.symm, fun i _ _ _ h => by simp at h, 0#64, rfl, ?_⟩
  rw [hseal]
  exact obj 0 (by omega)

/-! ## The launch kernel state -/

private theorem kW_rseq (tid : Nat) (a : OSWitness.Machine.VA × Nat × BitVec 32)
    (h : (kW tid).rseqReg tid = some a) : a.1 = rseqW := by
  simp only [ite_true, Option.some.injEq] at h; rw [← h]

private theorem userMem (n : Nat) (hn : n < 0x180) :
    (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem (BitVec.ofNat 64 n) = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pageByte n) :=
  (congrFun (congrArg View.mem view_eq) _).trans (witness_mem n hn)

private theorem inc1 (m : Nat) :
    BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem readLE_user : ∀ (n m : Nat), m + n ≤ 0x180 →
    OSWitness.Linux.readLE (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem (BitVec.ofNat 64 m) n =
      some (pageNat m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_user n (m + 1) (by omega)
    simp [OSWitness.Linux.readLE, userMem m (by omega), inc1 m, ih, pageNat]

/-- Nothing is stored aside at `kW`, so the process content is the user memory. -/
private theorem content_kW (tid : Nat) :
    OSWitness.Linux.space.content (kW tid) (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) =
      (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem := by
  funext va
  show ((userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem va <|> none) = _
  cases (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem va <;> rfl

/-- The witness page reads `0` at `rseq_cs` (`[0x148, 0x150)`). -/
theorem rseqCs_zero :
    OSWitness.Linux.readLE (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).mem (rseqW + 8#64) 8 = some 0 := by
  rw [show rseqW + 8#64 = BitVec.ofNat 64 0x148 from rfl, readLE_user 8 0x148 (by omega)]
  exact congrArg some (by decide +kernel)

/-- `LinuxQuiet` at `kW` on the witness's user side: every action is `SIG_DFL` (`HandledBlocked`
is vacuous), one thread, `rseq_cs` reads `0` and the rseq kernel fields `[0x140, 0x15c)` miss
`Fc` (code `[0x80, 0x10c)`, object bytes `[8, 40)`), `rseq_cs` is in the low half, no lazy-free
page. -/
theorem linuxQuiet_kW (tid : Nat) :
    LinuxQuiet tid FW (kW tid) (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) where
  handled := fun _ h => (h rfl).elim
  single := rfl
  rseq := fun a h => by
    rw [kW_rseq tid a h, content_kW]
    refine ⟨rseqCs_zero, fun va hF => ?_⟩
    have small : va.toNat < 0x140 := by
      rcases hF with ⟨j, hj, rfl⟩ | ⟨n, hn, rfl | rfl⟩ <;> bv_omega
    rintro ⟨w, ⟨b, hb, i, hi, rfl⟩, he⟩
    simp only [OSWitness.Linux.linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    unfold OSWitness.Contract.TagAlias at he
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp only [rseqW] at hi he <;> bv_omega
  low := fun a h i hi => by
    rw [kW_rseq tid a h]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  lazy := fun _ _ h => h

/-- `RseqCsIsolated` at `kW`: the `rseq_cs` bytes are in an anonymous read-write region (no vvar
byte), no sync location is declared and no byte has an owner. -/
theorem rseqIso_kW (tid : Nat) : RseqCsIsolated tid (kW tid) := fun _ _ _ _ => by
  refine ⟨fun _ ⟨r, hr, hb, _⟩ _ => ?_, fun h => h, fun _ _ h => by cases h⟩
  cases hr
  rcases hb with hb | ⟨_, hb⟩ <;> cases hb

private theorem launchRegs_stS :
    OSWitness.Linux.LaunchRegs (userRegs CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS)
      (V1LaunchK.launchAuxv (userRegs CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => V1LaunchK.launchAuxv_entry _⟩

private theorem resumeBase_stS : ResumeBase CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS := by
  unfold ResumeBase; decide +kernel

/-- The rseq-specific conditions at exec have no registered area.
The separate registered proofs above exercise the nonempty case. -/
private theorem quiet_execW (tid : Nat) :
    LinuxQuiet tid FW (execW tid) (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) ∧
      RseqCsIsolated tid (execW tid) := by
  have h := linuxQuiet_kW tid
  refine ⟨⟨h.handled,h.single,?_,?_,h.lazy⟩,?_⟩
  all_goals
    intro a reg
    rw [execW_unregistered] at reg
    cases reg

/-- **The launch at the witness**: Linux's launch admits `stS` with `execW tid`. -/
theorem launch_stS (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) :
    (OSWitness.Linux.linuxOS vvar vdso fa).launch.init CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS (execW tid) tid :=
  ⟨launchRegs_stS, V1LaunchK.launchKFor_launchK _ _, resumeBase_stS, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.btype,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.dit,
    Or.inr CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.ssbs, rfl⟩

/-! ## `TrustV`'s body at the launch run -/

/-- **`TrustV`'s body at the witness run** (base `0x80`, image `imgW`, footprint `FW`, any seal
offset `sealOff`): the view data and, at every post-seal card entry, the quiet entry, the window
clause and the own-step clause. The one entry, `stS`, is post-seal (`sealed_stS`). -/
theorem trustV_launch (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (sealOff : Nat) :
    SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main
      (runW vvar vdso fa (tidOf main) main) (execW (tidOf main)) [] [execW (tidOf main)] ∧
    ∀ (i0 : Nat) (s0 : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
      prevState (runW vvar vdso fa (tidOf main) main) main [] i0 = some s0 →
      s0.regs.PSTATE.EL = 0#2 →
      CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 0x80#64 pa pb ret 0x80#64 imgW (userSide s0) →
      Sealed 0x80#64 sealOff (userSide s0) →
      (∀ k, [execW (tidOf main)][i0]? = some k → LinuxQuiet (tidOf main) FW k (userSide s0) ∧
        RseqCsIsolated (tidOf main) k) ∧
      (∀ i s, InWindow (runW vvar vdso fa (tidOf main) main) main [] i0 ret i →
        prevState (runW vvar vdso fa (tidOf main) main) main [] i = some s →
        s.regs.PSTATE.EL = 0#2 → CardEntryS 0x80#64 pa pb s ∧ ResidentX 0x80#64 pa pb s) ∧
      (∀ i s s' k k', i0 ≤ i →
        InWindow (runW vvar vdso fa (tidOf main) main) main [] i0 ret (i + 1) →
        prevState (runW vvar vdso fa (tidOf main) main) main [] i = some s →
        ([] : List State)[i]? = some s' →
        [execW (tidOf main)][i]? = some k → [execW (tidOf main)][i + 1]? = some k' →
        OwnStepW (OSWitness.Linux.linuxOS vvar vdso fa)
          (fun k s kp p => p.regs.PSTATE.EL = 0#2 →
            CardEntryS 0x80#64 pa pb p ∧ ResidentX 0x80#64 pa pb p ∧
            ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) FW k (userSide s) kp (userSide p))
          real D (tidOf main) k s k' s') := by
  refine ⟨V1LaunchView.launchRun_seqViewData (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf
    (launch_stS vvar vdso fa (tidOf main)), ?_⟩
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret h0 _ hU _
  obtain ⟨rfl, rfl⟩ := V1LaunchView.launchRun_prevState (OSWitness.Linux.linuxOS vvar vdso fa) h0
  have hpa : pa = 0#64 := hU.x0.symm.trans cardEntryU_stS.x0
  have hpb : pb = 0#64 := hU.x1.symm.trans cardEntryU_stS.x1
  subst hpa hpb
  refine ⟨fun k hk => ?_, fun i s _ hs _ => ?_, fun _ _ _ _ _ _ _ _ hy => by simp at hy⟩
  · cases hk; exact quiet_execW _
  · obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState (OSWitness.Linux.linuxOS vvar vdso fa) hs
    exact ⟨cardEntryS_stS, residentX_stS⟩

/-- **`TrustV` itself** for any deployment whose executions are only `runW` (reviewer-2 MED-A). -/
theorem trustV_of_executes (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (sealOff : Nat)
    (hx : ∀ x, D.Executes x → x = runW vvar vdso fa (tidOf main) main) :
    TrustV vvar vdso fa real D tidOf main FW 0x80#64 0x80#64 imgW sealOff := by
  intro x h
  obtain rfl := hx x h
  exact ⟨execW (tidOf main), [], [execW (tidOf main)],
    trustV_launch vvar vdso fa real D tidOf main sealOff⟩

/-- `TrustV` at the v1 deployment whose one execution is `runW` (its other parameters as given). -/
theorem trustV_v1 (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (tidOf : Nat → Nat) (main : Nat) (sealOff : Nat)
    (path fp chip agree mt) :
    TrustV vvar vdso fa real
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp chip agree mt
        (· = runW vvar vdso fa (tidOf main) main))
      tidOf main FW 0x80#64 0x80#64 imgW sealOff :=
  trustV_of_executes vvar vdso fa real _ tidOf main sealOff fun _ h => h

/-! ## An env step and the `Event` law at the witness -/

private theorem linuxCfg_stS : OSWitness.Linux.LinuxCfg CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS where
  edscrNonDebug := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.software.edscrNonDebug
  mair := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.mair
  e0pd1 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.software.e0pd1
  noAlignCheck := by decide +kernel

/-- The Linux resume invariant at `stS` with `kW tid` (as `V1Witness.v1_resume_nonvacuous`). -/
theorem resumeInv_stS (tid : Nat) :
    OSWitness.Linux.linuxResumeInv CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS (kW tid) tid :=
  ⟨resumeBase_stS,
    fun _ _ _ => ⟨V1LaunchK.fullRegion, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl,
    linuxCfg_stS, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.dataBacked⟩

/-- The silent transition that keeps the user side and kernel state is admitted at `kW`: the
rseq area is registered but `rseq_cs = 0`, so it names no critical section and the PC stays
(`linuxRseq_critical_none`); the area is in a writable region, so no `SIGSEGV` is forced (Doug
D2276); nothing else changes. -/
theorem silent_kW (tid : Nat) :
    (OSWitness.Linux.gb10Faults OSWitness.Linux.linuxRseqOf).silent
      (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) (kW tid) tid (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) (kW tid) := by
  have hr : OSWitness.Linux.linuxRseqOf (kW tid) tid = some (OSWitness.Linux.linuxRseq rseqW) := by
    simp [OSWitness.Linux.linuxRseqOf, rseqW]
  -- Doug D2276: the rseq area at `rseqW` lies in `V1LaunchK.fullRegion` (writable), so the silent
  -- event takes the kept arm; `rseq_cs = 0` names no critical section, so the fixup keeps PC.
  have key : ∀ (reg : Option OSWitness.Contract.RseqReg) (k : OSWitness.Linux.LinuxK)
      (u : UserSide), reg = some (OSWitness.Linux.linuxRseq rseqW) →
      (∀ a, (⟨rseqW, 32⟩ : OSWitness.Contract.Buffer).Contains a →
        ∃ r, k.regions a = some r ∧ r.perms.write = true) →
      (OSWitness.Linux.linuxRseq rseqW).critical u.mem = none →
      OSWitness.Linux.SilentK reg k tid k k u u := by
    rintro _ k u rfl hw hc
    exact OSWitness.Linux.silentK_of_writable k (OSWitness.Linux.rseqWritable_linux rseqW k hw)
      (OSWitness.Linux.rseqRedirect_of_critical u hc)
  have hK := key _ (kW tid) (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS) hr (fun _ _ => ⟨_, rfl, rfl⟩)
    (OSWitness.Linux.linuxRseq_critical_none rseqW _ rseqCs_zero)
  refine ⟨?_, ⟨(kW tid).stored, (kW tid).lazyFree, hK⟩, fun _ _ => Or.inl rfl,
    fun _ _ => Or.inl rfl, fun _ h => h⟩
  change OSWitness.Contract.RseqUpdate (OSWitness.Linux.linuxRseqOf (kW tid) tid) _ _
  rw [hr]
  refine ⟨fun _ _ => rfl, rfl, fun _ _ => Or.inl fun _ _ => rfl, ?_⟩
  rw [OSWitness.Linux.linuxRseq_critical_none rseqW _ rseqCs_zero]

/-- **Env step, predicate and `Event` law at the witness** (reviewer-2 MED-2): from `(kW tid, stS)`
a one-step env chain to `(kW tid, stS)` (an identity hardware-flag `EnvStep`), `OwnStepW`'s
predicate at that endpoint, and the Linux `Event` for an asynchronous entry whose entry state is
`stS` itself, resuming at `stS` with `kW tid`. Scope: the `Event` law is satisfiable; no
`EntryStep` is exhibited (see the module doc). -/
theorem ownStepW_stS (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)) (tid : Nat)
    (hD : ∀ k tid u k' u', EnvStep (OSWitness.Linux.linuxOS vvar vdso fa) k tid u k' u' →
      D.envEffects k tid u k' u') :
    EnvChain (OSWitness.Linux.linuxOS vvar vdso fa) D tid (kW tid) CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS (kW tid)
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS ∧
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS.regs.PSTATE.EL = 0#2 →
        CardEntryS 0x80#64 0#64 0#64 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS ∧
        ResidentX 0x80#64 0#64 0#64 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS ∧
        ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) FW (kW tid) (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS)
          (kW tid) (userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS)) ∧
      (OSWitness.Linux.linuxOS vvar vdso fa).Event CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS (kW tid)
        tid
        (.resume CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS tid (kW tid)) := by
  refine ⟨V1LaunchView.envChain_one (O := OSWitness.Linux.linuxOS vvar vdso fa) (D := D) hD,
    fun _ => ⟨cardEntryS_stS, residentX_stS, viewKept_refl _ _ _ _⟩, ?_⟩
  have hasync : (entryOf CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS).kind ≠ .sync :=
    V1ResumeView.async_of_irq_pc (by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pc]; decide)
  refine .inr ?_
  simp only [hasync, ↓reduceIte]
  exact ⟨.silent, V1ResumeView.gb10_classify_async hasync, userSide CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS, kW tid,
    silent_kW tid, .inl (.inl ⟨fun sig => V1LaunchK.launchKFor_noDeliverable vvar vdso fa
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS tid tid sig, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS, rfl, resumeInv_stS tid, rfl⟩)⟩

/-! ## Witness audit (Doug D2060): the frame parameters are satisfiable -/

/-- The witness footprint is in the low half (`LowHalfFootprint`, the citation condition on `F`). -/
theorem lowHalf_FW : CertiFFI.Card.LowHalfFootprint FW := by
  have key : ∀ x : BitVec 64, x.toNat < 2 ^ 55 → x.getLsbD 55 = false := fun x hx => by
    rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow hx
  intro va h
  rcases h with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩ <;> apply key <;>
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- `CardFrame` holds of a return that changes nothing (any space, footprint, outputs, depth). -/
theorem cardFrame_refl {K : Type} (S : OSWitness.Contract.AddrSpaceSpec K)
    (F W : OSWitness.Machine.VA → Prop) (depth : Nat) (k : K) (u : UserSide) :
    CertiFFI.Card.CardFrame S F W depth k u k u :=
  ⟨by unfold CertiFFI.Card.PreservedV1; simp, fun _ _ _ _ => rfl⟩

/-- `CardOwnWrites` holds of a cycle that changes no byte. -/
theorem cardOwnWrites_refl (W : OSWitness.Machine.VA → Prop) (sp0 : OSWitness.Machine.VA)
    (depth : Nat) (u : UserSide) : CertiFFI.Card.CardOwnWrites W sp0 depth u u :=
  fun _ _ h => absurd rfl h

/-- **Joint card-entry non-vacuity** (boss/reviewer-2 D2060, without the chip conjunct): one EL0
state meets `CardEntryU`, `CardEntryS` and `ResidentX` together (`stS`: base and `lb` `0x80`,
`pa = pb = 0`, image `imgW`). The two objects alias here, the degenerate case: `CardEntryU` asks
no disjointness, and a disjoint-objects instance (`pa = 0`, `pb = 0x40`, as at `LtbCt0Witness.stK`)
is the representative one. -/
theorem cardEntry_nonvacuous_noChip :
    ∃ (s : State) (a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64) (img : Image),
      s.regs.PSTATE.EL = 0#2 ∧
      CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s) ∧
      CardEntryS base pa pb s ∧ ResidentX base pa pb s :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.el, cardEntryU_stS, cardEntryS_stS,
    residentX_stS⟩

/-- `CardEntryS.feat` at the W11 base state (burn-3 pre-review D, item 2): FEAT_DIT and FEAT_SSBS
are implemented in W11's chip configuration, which every card witness state inherits. -/
theorem feat_W11 : featureAt CertiFFI.Card.Tests.State.W11.st.regs .FEAT_DIT = true ∧
    featureAt CertiFFI.Card.Tests.State.W11.st.regs .FEAT_SSBS = true :=
  ⟨by decide +kernel, by decide +kernel⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
