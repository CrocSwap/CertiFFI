/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.TwoRunCycle
public import IsaWitness.Release.Export.TwoRunRetOff
public import IsaWitness.ModelIface.Arch.Export.QuietPoll

/-!
# `Generic.Card.LessThanBit.CT0`: CT0's statement for the card (O1, tworun; FOR REVIEW, rev 5)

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

open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
namespace CertiFFI.Generic.Card.LessThanBit

/-- The scratch registers carrying limb-derived values before step `k`: `x8 … x14` always (the
caller's values there are not assumed equal), and `x0` from step 34 on (`lsr x0, x8, #63`). -/
def secretGpr (k i : Nat) : Bool := (8 ≤ i && i ≤ 14) || (34 ≤ k && i = 0)

/-- The walk-read system registers outside the public set (launch-1's `WalkRegsEq` minus
`cyclePubE`): stage 2, MPAM, MECID, EL3/POR, debug/GIC/SPE signals. -/
def walkOff64 : Bank_BitVec_64 → Bool
  | .VTCR_EL2 | .VTTBR
  | .MPAM0_EL1 | ._MPAM1_EL1 | .MPAM2_EL2 | ._MPAM3_EL3 | .MPAMHCR_EL2 | .MPAMIDR_EL1
  | .MPAMSM_EL1 | .MPAMVPM0_EL2 | .MPAMVPM1_EL2 | .MPAMVPM2_EL2 | .MPAMVPM3_EL2
  | .MPAMVPM4_EL2 | .MPAMVPM5_EL2 | .MPAMVPM6_EL2 | .MPAMVPM7_EL2 | .MPAMVPMV_EL2
  | .MECID_P0_EL2 | .MECID_P1_EL2 | .VMECID_P_EL2
  | .MECID_A0_EL2 | .MECID_A1_EL2 | .VMECID_A_EL2 | .MECID_RL_A_EL3
  | .MAIR2_EL3 | .PIR_EL3 | .SCTLR2_EL3 | .POR_EL0 | .POR_EL1 | .POR_EL2 | .POR_EL3
  | .MDCCSR_EL0 | .OSLSR_EL1 | .OSDLR_EL1 | .MDCR_EL3 | ._SDER32_EL3 | .SDER32_EL2
  | .DBGPRCR_EL1 => true
  | _ => false

/-- The PSTATE fields the scope pins: all but the flags and the public `BTYPE`, `EL`, `IT`, `SS`,
`nRW` (masked to zero). -/
def pinPS (p : ProcState) : ProcState :=
  { p with N := 0, Z := 0, C := 0, V := 0, BTYPE := 0, EL := 0, IT := 0, SS := 0, nRW := 0 }

/-- **The walk baseline** (HIGH-B option A): the walk-read registers outside the public set equal
a card-level baseline `r0` (the claim is for every `r0`). With the public set this makes every
related pair agree on all the registers the EL0 walk reads (`WalkRegsEq`), so no pair premise is
needed. The card's EL0 steps write none of them. -/
def WalkBase (r0 : Regs) (s : State) : Prop :=
  (∀ reg, walkOff64 reg = true → s.regs.bank_BitVec_64 reg = r0.bank_BitVec_64 reg) ∧
  s.regs.bank_BitVec_128 ._VTTBR_EL2 = r0.bank_BitVec_128 ._VTTBR_EL2 ∧
  s.regs.bank_BitVec_32 ._EDSCR = r0.bank_BitVec_32 ._EDSCR ∧
  s.regs.bank_BitVec_32 ._DBGPRCR = r0.bank_BitVec_32 ._DBGPRCR ∧
  s.regs.bank_BitVec_32 ._DBGOSDLR = r0.bank_BitVec_32 ._DBGOSDLR ∧
  s.regs.bank_BitVec_32 .GICC_CTLR = r0.bank_BitVec_32 .GICC_CTLR ∧
  s.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
    r0.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  s.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
    r0.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  s.regs.bank_Option_InterruptID .__GIC_Active = r0.bank_Option_InterruptID .__GIC_Active ∧
  s.regs.bank_Option_InterruptID .__GIC_Pending = r0.bank_Option_InterruptID .__GIC_Pending ∧
  s.regs.bank_Signal .DBGEN = r0.bank_Signal .DBGEN ∧
  s.regs.bank_Signal .SPIDEN = r0.bank_Signal .SPIDEN ∧
  s.regs.bank_Signal .RLPIDEN = r0.bank_Signal .RLPIDEN ∧
  s.regs.bank_Signal .RTPIDEN = r0.bank_Signal .RTPIDEN ∧
  s.regs.bank_Bool .__apply_effective_shareability =
    r0.bank_Bool .__apply_effective_shareability ∧
  pinPS s.regs.PSTATE = pinPS r0.PSTATE

/-- The public-set filter before step `k`: drop the secret general-purpose registers. -/
def ltbKeep (k : Nat) : Loc → Bool
  | .gpr i => !secretGpr k i.val
  | _ => true

/-- Public registers before step `k` (`InGuardedPage` added: the fetch writes it from the public
walk, so it is equal in both runs after each fetch). -/
noncomputable def ltbPub (k : Nat) : List Loc :=
  (cyclePubP ++ [Loc.bBool .InGuardedPage]).filter (ltbKeep k)

theorem ltbKeep_of_ne {k : Nat} {l : Loc} (h : ∀ i, l ≠ .gpr i) : ltbKeep k l = true := by
  cases l <;> simp_all [ltbKeep]

theorem nongpr_req :
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.endReads, ∀ i, l ≠ Loc.gpr i) ∧
    (∀ l ∈ IsaWitness.ModelIface.Step.TwoRun.ssReads, ∀ i, l ≠ Loc.gpr i) := by
  decide

/-- `ltbPub k` meets the instruction step's per-location premises (review-ct LOW-2): the
`cyclePubP` conditions, and `InGuardedPage` (in `endFp`) checked by `decide`. -/
theorem ltbPub_ok (k : Nat) : CyclePubOK (ltbPub k) := by
  have E : CyclePubOK cyclePubP := by
    obtain ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, hreads, hen, hss, -⟩ := cyclePubP_joint
    exact ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, by decide, hreads, hen, hss⟩
  have src : ∀ {l}, l ∈ ltbPub k → l ∈ cyclePubP ∨ l = Loc.bBool .InGuardedPage := by
    intro l hl
    have := (List.mem_filter.mp hl).1
    simpa using this
  have kp : ∀ {l}, l ∈ cyclePubP → (∀ i, l ≠ .gpr i) → l ∈ ltbPub k := fun hl hn =>
    List.mem_filter.mpr ⟨List.mem_append_left _ hl, ltbKeep_of_ne hn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rcases src hl with h | rfl
    · exact E.no l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpA l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.amb l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.cond l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.rest l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.vlow l h
    · decide
  · intro l hl; rcases src hl with h | rfl
    · exact E.fpE l h
    · decide
  · exact kp E.pc (by intro i h; cases h)
  · intro l hl; exact kp (E.reads l hl) (nongpr_req.1 l hl)
  · intro l hl; exact kp (E.en l hl) (nongpr_req.2 l hl)
  · exact kp E.ss (by intro i h; cases h)

/-- The 32 limb bytes at `p + 8` in the EL0 read view (`el0ReadByte?`, the view `CardEntryS` and
`XView` use): readable, over Normal leaves, and their PAs (the read view's translation) in `sec`. -/
def LimbPAs (p : BitVec 64) (sec : Nat → Prop) (s : State) : Prop :=
  ∀ i, i < 32 → (Translate.el0ReadByte? s (p + 8 + BitVec.ofNat 64 i)).isSome ∧
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf s (p + 8 + BitVec.ofNat 64 i) ∧
    ∀ c, Translate.cfgAt s (p + 8 + BitVec.ofNat 64 i) = some c →
    ∀ pa u, Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := false, read := true, write := false, aligned := true }
      (p + 8 + BitVec.ofNat 64 i)) = some (pa, u) → sec pa.toNat

/-- The deployment scope before step `k`. -/
def LtbScope (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (k : Nat) (s : State) :
    Prop :=
  s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ CodeImage base s ∧ WalkBase r0 s ∧
  (k = 0 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb) ∧
  LimbPAs pa sec s ∧ LimbPAs pb sec s ∧
  Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
  IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
  featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs ∧
  FetchReady (fun p => ¬ sec p) s ∧ IsaWitness.Forms.TwoRun.ProfInv s.regs ∧
  featureAt s.regs .FEAT_PMUv3_ICNTR = false

/-- The label before step `k`. -/
noncomputable def ltbLab (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (k : Nat) :
    SLab where
  lab := { pub := ltbPub k, pubMem := fun p => ¬ sec p, inv := fun _ => True }
  sinv := LtbScope base pa pb sec r0 k

/-- **CT0 for the card** (statement): two runs from states public-equal at entry produce the
same observations over the card's 35 steps, entry to return, both return to the caller's `x30`,
and end public-equal. -/
noncomputable def CT0LessThanBit (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) : Prop :=
  ∀ s s' t, SLow (ltbLab base pa pb sec r0 0) s s' →
    IsaWitness.Std.Leak.UserContentRegsEq s.regs s'.regs → RunG (UserCycle real inv) 35 s t →
    ∃ t', RunG (UserCycle real inv) 35 s' t' ∧
      SameObs IsaWitness.Std.Leak.eraseValue s t s' t' ∧
      t.regs._PC = s.regs.gpr[30] ∧ t'.regs._PC = t.regs._PC ∧
      Low (ltbLab base pa pb sec r0 35).lab t t'

end CertiFFI.Generic.Card.LessThanBit
