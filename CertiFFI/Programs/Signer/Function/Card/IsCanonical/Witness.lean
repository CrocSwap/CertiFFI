/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.WitnessLayout
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.WitnessPage
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.WitnessFootprint
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.WitnessRun
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.Claim
public import CertiFFI.Programs.Signer.Function.Card.TrustVG
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Start
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Standard.V1LaunchView
public import OSWitness.Standard.V1ResumeView
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1
public import CertiFFI.Card.Runtime.Proofs.HeapNonVacuity
/-!
# CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness (D2049-3 non-vacuity of `iscTrust`'s family, sve-byte)

The isCanonical stub's trust premise is one `TrustVGP` over isCanonical's entries (`IscE`,
`iscEntry`, `iscSys`). This module shows its entry clauses are jointly satisfiable at a concrete
isCanonical entry state, at the same strength as surge's LessThanBit witness (reviewer-2 MED-B;
boss/reviewer-3 00:48Z: the generic `TrustVGP` level, not a `LaunchRecord`).

The state is `CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.stS` (W11 tables; isCanonical's 57 words at
page offset `0x48`; PC `0x48`; `x0 = SP = x30 = x29 = 0`; the seal record's saved LR
`sealLR` (the image's seal offset above base `0x48`) at VA `8`, which is also limb `l0` of the argument object at `pa = 0`). The zero-step view uses unregistered `execW tid`.
The separate kernel state `kW tid` registers thread `tid`'s rseq area at `0x140` (bytes `[0x12c, 0x180)` are zero, so
`rseq_cs = 0`).

The kernel-state part (`kW`, `linuxQuiet_kW`, `rseqIso_kW`, `launch_stS`, `silent_kW`,
`resumeInv_stS`, `ownStepW_stS`) is COPIED, with attribution, from surge-program-a's
`CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness` (phasec/surge-f4r3), adapted to this state and
footprint. surge OK'd the copy (00:55Z) and will export parametric versions; this module will cite
them then.

Scope (reviewer-3 C3):
* WITNESSED at the one entry state, for every `e` with `iscEntry`: `EntryU` (incl. `retOut`,
  `spAlign`, the eight limbs), `Sealed 0x48 sealOff` (for `addr 0x48 sealOff = sealLR`), `iscSys` (`EntryS` and `ResidentI`),
  `LinuxQuiet` and `RseqCsIsolated` at `kW` for the footprint `FW`;
* `FW` has iscFv's three components (reviewer-3 C2): the code bytes (the image-like term,
  `[0x48, 0x12c)`), the argument object `[0, 0x48)`, and a stack term `[sp0, 0x10)` with
  `sp0 = 0`, all low-half. STATED LIMITATION: the W11 window is `0..0x180`, so the stack term
  overlaps the seal record and the object (no separate stack page);
* VACUOUS: the window steps (the run stops at its first state: no own step, so `OwnStepW` is not
  exercised; `ownStepW_stS` shows only that the env chain, the predicate and the Linux `Event` law
  are satisfiable at `stS`, as surge's), and the launch pin's `AtLaunch` (stated at
  `AtLaunch := True`);
* GENERIC: the deployment, the Sail instance, `tidOf`/`main`; no `LaunchRecord` (the W11 layout
  cannot host the signer image at a realistic base).
Model-level, not Linux-realizable (VA 0 is below `mmap_min_addr`; D-SEALMARK).
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (Sealed InWindow SeqViewV1Data LaunchPin RseqCsIsolated)
open CertiFFI.Programs.Signer.Function.Card.IsCanonical

local notation "VA" => OSWitness.Machine.VA
local notation "S" => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.stS

private theorem addr_ofNat (m k : Nat) :
    addr (BitVec.ofNat 64 m) k = BitVec.ofNat 64 (m + k) := by
  unfold addr; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem view_eq : CertiFFI.Card.OS.Standard.abiView (userSide S) = CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView S :=
  CertiFFI.Card.OS.Standard.abiView_userSide _ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.el

theorem witness_mem (n : Nat) (hn : n < 0x180) :
    (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView S).mem (BitVec.ofNat 64 n) = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.pageByte n) :=
  (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.readByte n hn).1

/-- The code page's bytes `[m, m + n)` as a little-endian number. -/
private def pageNat (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.pageByte m).toNat + 256 * pageNat (m + 1) n

private theorem readLE_page : ∀ (n m : Nat), m + n ≤ 0x180 →
    readLE (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView S) (BitVec.ofNat 64 m) n = some (pageNat m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_page n (m + 1) (by omega)
    simp [readLE, witness_mem m (by omega), addr_ofNat, ih, pageNat]

/-- The object at VA 0: limb 0 is the seal record's saved LR, the others are 0. -/
private theorem obj : ∀ i < 8,
    read64 (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView S) (addr (BitVec.ofNat 64 0) (8 + 8 * i)) =
      some (limbsW.getD i 0) := by
  intro i hi
  unfold read64
  rw [addr_ofNat, readLE_page 8 _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- **The user-side entry facts at the witness**, for any argument value whose limbs are
`limbsW`. -/
theorem entryU_stS {A : Type} (limbs : A → List (BitVec 64)) (a : A) (ha : limbs a = limbsW) :
    EntryU limbs a 0x48#64 0#64 0#64 (userSide S) where
  pc := by rw [view_eq, CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc _ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.el]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.pc
  x0 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.x0
  x30 := by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.x30
  retOut := by
    intro j hj h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  retLow := by decide
  obj := by rw [view_eq, ha]; exact obj
  bound := by decide
  boundBase := by decide
  align := by decide
  btype := by
    show (OSWitness.Machine.userRegs S).btype = 0#2
    simp [OSWitness.Machine.userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.btype]
  il := by
    show (OSWitness.Machine.userRegs S).il = 0#1
    simp [OSWitness.Machine.userRegs, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.el, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.il]
  spAlign := by rw [view_eq]; decide +kernel

private theorem objVA (i : Nat) (_hi : i < 64) :
    (0#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

/-- **The system-side entry facts at the witness.** -/
theorem entryS_stS : EntryS 0x48#64 0#64 S where
  rdd := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.readDescDisjoint
  leaf := fun i hi _ => by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS, objVA i hi]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.normalLeaf _ (by omega)
  walks := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]
    intro j _ c hc
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.readsBacked _ c hc _
  host := by
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; unfold CertiFFI.Programs.Signer.Function.Card.LessThanBit.HostCfg
    exact ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.regime, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.tge, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.irq⟩
  chip := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.chip
  os := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.maintained
  run := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.entryRun
  cfgScope := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.cfgScope
  emu := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.emu
  user := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.userP
  cfg0 := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.cfg0
  btypeNext := by rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.seeReset_stS]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.btypeNext
  feat := ⟨by decide +kernel, by decide +kernel⟩

private theorem lowVA (j : Nat) (_hj : j < 0x180) (base : Nat) (_hb : base + j < 0x180) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 j = BitVec.ofNat 64 (base + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **Residency at the witness**: the 72 argument bytes read at EL0, the 228 code bytes fetch. -/
theorem residentI_stS : ResidentI 0x48#64 0#64 S := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [show (0#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 j by
      apply BitVec.eq_of_toNat_eq; simp]
    rw [(CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.readByte _ (by omega)).1]; rfl
  · rw [show (0x48#64 : BitVec 64) = BitVec.ofNat 64 0x48 from rfl,
      lowVA j (by omega) 0x48 (by omega)]
    exact (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.readByte _ (by omega)).2

/-- **The seal marker at the witness**: the chain `[0]` from `x29 = 0`; the record's saved-LR slot
is VA `8`, which holds `sealLR` (also limb `l0`): post-seal for any seal offset `sealOff` with
`addr 0x48 sealOff = sealLR` (no image literal here, Doug D2177; the program side decides it at
its generated seal offset). -/
theorem sealed_stS (sealOff : Nat) (hseal : addr 0x48#64 sealOff = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.sealLR) :
    Sealed 0x48#64 sealOff (userSide S) := by
  unfold Sealed; rw [view_eq]
  have h29 : CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.stS.regs.gpr[29] = 0#64 := by decide +kernel
  refine ⟨[0#64], congrArg some h29.symm, fun i _ _ _ h => by simp at h, 0#64, rfl, ?_⟩
  rw [hseal]
  exact obj 0 (by omega)

/-! ## The launch kernel state (copied from surge-program-a's LessThanBit witness) -/

private theorem kW_rseq (tid : Nat) (a : VA × Nat × BitVec 32)
    (h : (kW tid).rseqReg tid = some a) : a.1 = rseqW := by
  simp only [ite_true, Option.some.injEq] at h; rw [← h]

private theorem userMem (n : Nat) (hn : n < 0x180) :
    (userSide S).mem (BitVec.ofNat 64 n) = some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.pageByte n) :=
  (congrFun (congrArg View.mem view_eq) _).trans (witness_mem n hn)

private theorem inc1 (m : Nat) :
    BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem readLE_user : ∀ (n m : Nat), m + n ≤ 0x180 →
    OSWitness.Linux.readLE (userSide S).mem (BitVec.ofNat 64 m) n = some (pageNat m n)
  | 0, _, _ => rfl
  | n + 1, m, h => by
    have ih := readLE_user n (m + 1) (by omega)
    simp [OSWitness.Linux.readLE, userMem m (by omega), inc1 m, ih, pageNat]

private theorem content_kW (tid : Nat) :
    OSWitness.Linux.space.content (kW tid) (userSide S) = (userSide S).mem := by
  funext va
  show ((userSide S).mem va <|> none) = _
  cases (userSide S).mem va <;> rfl

/-- The witness page reads `0` at `rseq_cs` (`[0x148, 0x150)`). -/
private theorem rseqCs_zero :
    OSWitness.Linux.readLE (userSide S).mem (rseqW + 8#64) 8 = some 0 := by
  rw [show rseqW + 8#64 = BitVec.ofNat 64 0x148 from rfl, readLE_user 8 0x148 (by omega)]
  exact congrArg some (by decide +kernel)

/-- `LinuxQuiet` at `kW` for `FW`: the rseq kernel fields `[0x140, 0x15c)` miss `FW` (which lies
in `[0, 0x12c)`). -/
theorem linuxQuiet_kW (tid : Nat) : LinuxQuiet tid FW (kW tid) (userSide S) where
  handled := fun _ h => (h rfl).elim
  single := rfl
  rseq := fun a h => by
    rw [kW_rseq tid a h, content_kW]
    refine ⟨rseqCs_zero, fun va hF => ?_⟩
    have small : va.toNat < 0x140 := by
      rcases hF.2 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | hlt <;> bv_omega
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

/-- `RseqCsIsolated` at `kW`. -/
theorem rseqIso_kW (tid : Nat) : RseqCsIsolated tid (kW tid) := fun _ _ _ _ => by
  refine ⟨fun _ ⟨r, hr, hb, _⟩ _ => ?_, fun h => h, fun _ _ h => by cases h⟩
  cases hr
  rcases hb with hb | ⟨_, hb⟩ <;> cases hb

private theorem launchRegs_stS :
    OSWitness.Linux.LaunchRegs (userRegs S) (V1LaunchK.launchAuxv (userRegs S).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => V1LaunchK.launchAuxv_entry _⟩

private theorem resumeBase_stS : ResumeBase S := by
  unfold ResumeBase; decide +kernel

/-- The rseq-specific conditions at exec have no registered area.
The separate registered proofs above exercise the nonempty case. -/
private theorem quiet_execW (tid : Nat) :
    LinuxQuiet tid FW (execW tid) (userSide S) ∧
      RseqCsIsolated tid (execW tid) := by
  have h := linuxQuiet_kW tid
  refine ⟨⟨h.handled,h.single,?_,?_,h.lazy⟩,?_⟩
  all_goals
    intro a reg
    rw [execW_unregistered] at reg
    cases reg

/-- **The launch at the witness**: Linux's launch admits `stS` with `execW tid`. -/
theorem launch_stS (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid : Nat) :
    (OSWitness.Linux.linuxOS vvar vdso fa).launch.init S (execW tid) tid :=
  ⟨launchRegs_stS, V1LaunchK.launchKFor_launchK _ _, resumeBase_stS, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.btype,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.dit, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.ssbs, rfl⟩

/-! ## The isCanonical `TrustVGP` at the launch run -/

/-- **`TrustVGBody` at the witness run** for isCanonical's entries (base and `lb` `0x48`, any seal
offset `sealOff`, footprint `FW`): at every post-seal isCanonical entry, the quiet entry, the
window clause (`iscSys`) and the own-step clause. The one entry, `stS`, is post-seal
(`sealed_stS`) and satisfies `iscEntry` for any argument with limbs `limbsW` (`entryU_stS`). -/
theorem trustVGBody_launch {A : Type} (limbs : A → List (BitVec 64)) (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (sealOff : Nat) :
    CertiFFI.Programs.Signer.Function.Card.TrustVG.TrustVGBody vvar vdso fa real D tidOf main 0x48#64 sealOff
      (iscEntry limbs 0x48#64) (fun e => e.ret) (fun _ => FW) (iscSys 0x48#64)
      (runW vvar vdso fa (tidOf main) main) [] [execW (tidOf main)] := by
  intro i0 s0 e h0 _ hE _
  obtain ⟨rfl, rfl⟩ := V1LaunchView.launchRun_prevState (OSWitness.Linux.linuxOS vvar vdso fa) h0
  have hpa : e.pa = 0#64 := hE.1.x0.symm.trans (by rw [view_eq]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.x0)
  refine ⟨fun k hk => ?_, fun i s _ hs _ => ?_, fun _ _ _ _ _ _ _ _ hy => by simp at hy⟩
  · cases hk; exact quiet_execW _
  · obtain ⟨-, rfl⟩ := V1LaunchView.launchRun_prevState (OSWitness.Linux.linuxOS vvar vdso fa) hs
    unfold iscSys; rw [hpa]
    exact ⟨entryS_stS, residentI_stS⟩

/-- **The isCanonical `TrustVGP` itself** for any deployment whose executions are only `runW`,
with the launch pin at any `entryPC` (`AtLaunch := True`, vacuous by design: see the scope). -/
theorem trustVGP_of_executes {A : Type} (limbs : A → List (BitVec 64)) (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (entryPC : VA) (sealOff : Nat)
    (hx : ∀ x, D.Executes x → x = runW vvar vdso fa (tidOf main) main) :
    CertiFFI.Programs.Signer.Function.Card.TrustVG.TrustVGP vvar vdso fa real D tidOf main 0x48#64 sealOff
      (iscEntry limbs 0x48#64) (fun e => e.ret) (fun _ => FW) (iscSys 0x48#64)
      (LaunchPin vvar vdso fa main entryPC (fun _ _ => True)) := by
  intro x h
  obtain rfl := hx x h
  exact ⟨execW (tidOf main), [], [execW (tidOf main)],
    V1LaunchView.launchRun_seqViewData (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf
      (launch_stS vvar vdso fa (tidOf main)),
    fun _ _ _ => trivial, trustVGBody_launch limbs vvar vdso fa real D tidOf main sealOff⟩

private theorem sp_stS : (CertiFFI.Card.OS.Standard.abiView (userSide S)).sp = 0#64 := by
  rw [view_eq]; decide +kernel

/-- The entry facts hold TOGETHER at the witness for a concrete entry (the non-vacuity content,
reviewer-3): `iscEntry`, `Sealed`, `iscSys`, `LinuxQuiet` and `RseqCsIsolated`. -/
theorem entry_jointly {A : Type} (limbs : A → List (BitVec 64)) (a : A) (ha : limbs a = limbsW)
    (tid : Nat) (sealOff : Nat) (hseal : addr 0x48#64 sealOff = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.sealLR) :
    iscEntry limbs 0x48#64 ⟨a, 0#64, 0#64, 0#64⟩ (userSide S) ∧
      Sealed 0x48#64 sealOff (userSide S) ∧ iscSys 0x48#64 ⟨a, 0#64, 0#64, 0#64⟩ S ∧
      LinuxQuiet tid FW (kW tid) (userSide S) ∧ RseqCsIsolated tid (kW tid) :=
  ⟨⟨entryU_stS limbs a ha, sp_stS⟩, sealed_stS sealOff hseal,
    ⟨entryS_stS, residentI_stS⟩, linuxQuiet_kW tid, rseqIso_kW tid⟩

/-- **The isCanonical witness, bundled** (reviewer-3 A1; cite THIS name): at the one run `runW`,
view index 0 is `stS`, an EL0 state that is an isCanonical entry (`iscEntry`, for any argument with
limbs `limbsW`) and post-seal (`Sealed`), and `TrustVGBody` holds of that run. So the body's entry
clause is discharged at a concrete state, not vacuously. -/
theorem isc_witness {A : Type} (limbs : A → List (BitVec 64)) (a : A) (ha : limbs a = limbsW)
    (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (sealOff : Nat)
    (hseal : addr 0x48#64 sealOff = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.sealLR) :
    prevState (runW vvar vdso fa (tidOf main) main) main [] 0 = some S ∧
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.stS.regs.PSTATE.EL = 0#2 ∧
      iscEntry limbs 0x48#64 ⟨a, 0#64, 0#64, 0#64⟩ (userSide S) ∧
      Sealed 0x48#64 sealOff (userSide S) ∧
      CertiFFI.Programs.Signer.Function.Card.TrustVG.TrustVGBody vvar vdso fa real D tidOf main 0x48#64 sealOff
        (iscEntry limbs 0x48#64) (fun e => e.ret) (fun _ => FW) (iscSys 0x48#64)
        (runW vvar vdso fa (tidOf main) main) [] [execW (tidOf main)] :=
  ⟨V1LaunchView.launchRun_prevState_zero (O := OSWitness.Linux.linuxOS vvar vdso fa) _ _ _,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.el, (entry_jointly limbs a ha (tidOf main) sealOff hseal).1,
    sealed_stS sealOff hseal, trustVGBody_launch limbs vvar vdso fa real D tidOf main sealOff⟩

/-- **Non-vacuity at a concrete deployment** (reviewer-3 A3, as l6-prove's `trustVL_nonvacuous`):
the v1 GB10 deployment in the stub's own form (l6-prove's `signerD`: `gb10Chip F₀`, `agree` and
`maintains` by theorem) whose one execution is `runW` DOES execute `runW`, and the isCanonical
`TrustVGP` holds at it. This rules out reading `trustVGP_of_executes` at a deployment with no
execution. -/
theorem isc_nonvacuous {A : Type} (limbs : A → List (BitVec 64)) (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (tidOf : Nat → Nat) (main : Nat) (path : List UInt8)
    (fp : State → List Buffer) (F₀ : ArmFull.Feature → Bool) (entryPC : VA) (sealOff : Nat) :
    DeploymentConstraints.Executes
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp
        (OSWitness.Standard.V1Cfg.gb10Chip F₀) (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
        (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE)
        (· = runW vvar vdso fa (tidOf main) main))
      (runW vvar vdso fa (tidOf main) main) ∧
    CertiFFI.Programs.Signer.Function.Card.TrustVG.TrustVGP vvar vdso fa real
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp
        (OSWitness.Standard.V1Cfg.gb10Chip F₀) (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
        (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE)
        (· = runW vvar vdso fa (tidOf main) main))
      tidOf main 0x48#64 sealOff
      (iscEntry limbs 0x48#64) (fun e => e.ret) (fun _ => FW) (iscSys 0x48#64)
      (LaunchPin vvar vdso fa main entryPC (fun _ _ => True)) :=
  ⟨rfl, trustVGP_of_executes limbs vvar vdso fa real _ tidOf main entryPC sealOff fun _ h => h⟩

/-! ## The heap side at the same entry (reviewer-3 C3) -/

/-- **The generic Lean heap premise holds with the witness's argument object LIVE** at the same
entry state `stS` and the same block `(pa, 72) = (0, 72)` (header and the eight limbs `limbsW`
read by `entryU_stS`): `leanHeapPremise_with_entry` (lane CC) at that block, with the kernel-written
bytes `KWw` disjoint from it. -/
theorem heap_with_entry (step : State → State → Prop)
    (proj : State → CertiFFI.Card.Rules.Std.Cycle.Call.CallViewW)
    (content : State → VA → Option (BitVec 8)) (Terminal : State → Prop)
    (allocEntry freeEntry : VA) (sz K : Nat) :
    CertiFFI.Card.Runtime.LeanHeapPremise step proj content KWw (fun _ _ => False) Terminal LW
      allocEntry freeEntry sz K (fun s b => s = S ∧ b = [(0#64, 72)]) :=
  CertiFFI.Card.Runtime.leanHeapPremise_with_entry step proj content KWw Terminal LW allocEntry
    freeEntry sz K S 0#64 72 fun va ⟨j, hj, hva⟩ => by
      refine ⟨id, id, id, fun ⟨i, hi, hk⟩ => ?_⟩
      subst hva
      unfold addr rseqW at hk
      have := congrArg BitVec.toNat hk
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega

end CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
