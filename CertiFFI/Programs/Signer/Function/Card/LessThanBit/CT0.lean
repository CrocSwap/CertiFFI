/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Walk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Public
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Labels
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll

/-!
# `Card.LessThanBit.CT0`: CT0's statement for the card (O1, tworun; FOR REVIEW, rev 5)

**Claim** (`CT0LessThanBit base pa pb sec r0`, cited for every `sec` with `LimbPAs` and `FetchReady
(¬ sec)` and every walk baseline `r0`): run the card's 35 words from `base` twice, from two states
that agree on everything public, where public is everything except the bytes of the two secret
32-byte limb objects (`[pa + 8, pa + 40)`, `[pb + 8, pb + 40)`, whose physical pages are in `sec`)
and the card's scratch registers `x8 … x14`. Then the 35-step runs, from entry to the return (the
35th step is `RET`), produce the same observations (`SameObs eraseValue`: the same events, with
values erased, so the same PCs, memory addresses and access kinds), both return to the caller's
`x30`, and end in states that agree on everything public except the result register `x0` (secret
after word 33). Uninterrupted window only: a run with a kernel entry inside the window is not a
`RunG 35` run of `UserCycle`, so CT0 says nothing about it.

* The **program**: `words` at `base`, bound in the scope by `CodeImage base` (the 140 code bytes in
  the EL0 fetch and read views, as `XView`/`CardEntryU.code`); `FetchReady (¬ sec)` makes them
  public. The **secret**: the limb bytes (memory outside `pubMem`) and the scratch registers.
* **Labels** (`ltbLab sec k`, one per step `k`): public registers `ltbPub k` = the cycle's public
  set `cyclePubP` (`cyclePubE` plus the SPE/PMU profiling controls, Doug D2190) without
  `x8 … x14` (and without `x0` from step 34 on); public memory = every PA
  outside `sec`. `x0`, `x1` (the limb pointers, LDP bases at words 0, 1, 12, 15) and `x30` (the
  return address) are public.
* **Scope** (`LtbScope base pa pb sec k`, in each label's `sinv`): at word `k`'s PC; the code
  image; `x0 = pa`, `x1 = pb` at entry; the limb bytes readable in the EL0 read view (the view
  `CardEntryS`/`XView` use) over Normal leaves, with their PAs in `sec`;
  `Debug.Off` (no self-hosted debug, PMU and SPE
  quiet), `Debug.UserCtx` (EL0 AArch64), no FEAT_NMI, no interrupt pending (`QuietPend`,
  `CC-TR-IRQPUBLIC`), FEAT_TME off, `BttNotReset`, `EdesrZero`, `FetchReady` on the public memory
  (`CC-TR-CODEPUB`), `ProfInv` (BTYPE 0, no GCS), no FEAT_PMUv3_ICNTR (a chip-configuration
  fact; evidence row via runtime-arch); and the walk baseline `WalkBase r0`: both runs have the
  same value as `r0` in each of the walk-read system registers outside the public set: `VTCR_EL2`,
  `VTTBR`, `VTTBR_EL2` (stage 2); `MPAM0_EL1`, `MPAM1_EL1`, `MPAM2_EL2`, `MPAM3_EL3`,
  `MPAMHCR_EL2`, `MPAMIDR_EL1`, `MPAMSM_EL1`, `MPAMVPM0..7_EL2`, `MPAMVPMV_EL2` (MPAM);
  `MECID_P0_EL2`, `MECID_P1_EL2`, `VMECID_P_EL2`, `MECID_A0_EL2`, `MECID_A1_EL2`, `VMECID_A_EL2`,
  `MECID_RL_A_EL3` (MECID); `MAIR2_EL3`, `PIR_EL3`, `SCTLR2_EL3`, `POR_EL0..3`; `MDCCSR_EL0`,
  `OSLSR_EL1`, `OSDLR_EL1`, `MDCR_EL3`, `SDER32_EL3`, `SDER32_EL2`, `DBGPRCR_EL1`, `EDSCR`,
  `DBGPRCR`, `DBGOSDLR`, `GICC_CTLR`, `SPESampleCounterPending`, `SPESampleCounterValid`, the GIC
  active/pending interrupt, the `DBGEN`/`SPIDEN`/`RLPIDEN`/`RTPIDEN` signals,
  `__apply_effective_shareability`; and the same PSTATE apart from the flags `NZCV` and the public
  `BTYPE`, `EL`, `IT`, `SS`, `nRW` (so both runs have equal `DIT`, `SSBS`, `TCO`, `PAN`, `DAIF`,
  ...). The claim is for every `r0`, i.e. the two runs agree on these registers (Doug's
  accepted `CC-TR-SYSREGEQ`, narrowed to the walk).
* **Claim conditions**: `CC-TR-UNKNOWN` (`Low.choice` in `SLow`), `CC-TR-IRQPUBLIC` (`QuietPend`),
  `CC-TR-CODEPUB` (`FetchReady`), and `CC-TR-SYSREGEQ` as a condition on the START PAIR
  (`UserContentRegsEq s.regs s'.regs`: the two runs start with equal registers outside EL0 user
  content; the PMU and other ambient registers are excluded from every label's public set, so
  this cannot be a fact about the label: review-ct/burn-3 HIGH-B). With launch-1's walk
  congruence (O11) the fetch needs only `WalkRegsEq`, which `WalkBase r0` (in the scope) and the
  public set give for every related pair; the start-pair premise is then deleted.
* **Not covered**: timing, including operand-dependent latency; `PSTATE.DIT = 0` at entry (Doug
  D1983: DIT = 1 is the basis of the timing levels CT1/CT2); runs with a kernel entry inside the
  window (the env-step lift, open); SIMD low halves `d8 … d15` across a resume; pre-seal calls
  (the card instance quantifies over post-seal TrustV runs); runs at different memory layouts
  (ASLR: public memory and public control registers make both runs share one layout); any
  observer beyond the architectural one (the observations are the model's events: PCs, addresses,
  access kinds; no caches, predictors or other microarchitectural state).

Public base (Doug D2190): `cyclePubP` = `cyclePubE` plus `profPubLocs` (`MDCR_EL3`,
`PMBLIMITR_EL1`, `PMBSR_EL1`, `PMSCR_EL1`, `PMSCR_EL2`, `PMSIDR_EL1`): EL1/EL2/EL3 profiling
configuration that EL0 cannot write, so the related runs agree on it. The `RET` step's branch
profiling reads it.
-/

@[expose] public section
set_option autoImplicit false

open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit

theorem ltbKeep_of_ne {k : Nat} {l : Loc} (h : ∀ i, l ≠ .gpr i) : ltbKeep k l = true := by
  cases l <;> simp_all [ltbKeep]

theorem nongpr_req :
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.endReads, ∀ i, l ≠ Loc.gpr i) ∧
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.ssReads, ∀ i, l ≠ Loc.gpr i) := by
  decide

/-- `ltbPub k` meets the instruction step's per-location premises (review-ct LOW-2): the
`cyclePubP` conditions, and `InGuardedPage` (in `endFp`) checked by `decide`. -/
theorem ltbPub_ok (k : Nat) : CyclePubOK (ltbPub k) :=
  CertiFFI.Card.Rules.Release.Export.CT0AluCard.cyclePubOK_filterP (ltbKeep k)
    (fun _ h => ltbKeep_of_ne h)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
