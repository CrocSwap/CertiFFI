/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CT1Lift
public import CertiFFI.Grades.Interface.CT2
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Envelope

/-!
# `CertiFFI.Card.Walk.CT2Envelope`: generic CT2 R0–R4 envelope and residue lift (D2920 Phase 3)

Generic architectural residue and envelope lift proving CT2.R0 through CT2.R4 for any zero-alloc,
stack-bounded constant-time body wrapped in an AArch64 DIT + SSBS + SB + R0/R1/R2 scrub envelope:
1. **R0 (GPR residue)**: zero-scrub of caller-saved scratch registers `x1..x18` + public return
   register `x0` agreement + AAPCS64 callee-saved (`x19..x30`, `SP_EL0`) restoration implies
   `Agree (residueGprSpec pol ++ pol.pubArgRegs) t₁.regs t₂.regs` and `Agree calleeSavedLocs`.
2. **R1 (NZCV residue)**: constant-flag scrub (`subs xzr, xzr, xzr` or `msr nzcv, xzr`) implies
   `Agree nzcvLocs t₁.regs t₂.regs`.
3. **R2 (Written memory residue)**: fixed-depth 16-byte-aligned stack scrub loop (`m` pairs =
   `16 * m` bytes, e.g., `m = 256` -> 4096 bytes) + frame-slot scrub (`[sp + 16, sp + 24)`)
   zeroes every non-output written physical byte when all non-output body writes fall inside the
   scrubbed window (zero heap allocations).
4. **R3 (FP/SIMD vacuity)**: discharged from `CT1Lift.CT1KernelCert.not_runUsesFpSimd`.
5. **R4 (SVE/SME V1+V2 vacuity)**: discharged from `CT1Lift.CT1KernelCert.runNoSveSmeV2_of_obs`.
6. **Envelope lifecycle (`EnvelopeContract`)**: packages caller `PSTATE.DIT` save/set/restore,
   `PSTATE.SSBS` `0`-window & `1`-restore (recording caller `SSBS = 1` in `X_env`), and `SB`
   barriers — parameterized cleanly over `SsbsStep`/`SbStep` hooks so it compiles on IW v0.15
   today and instantiates directly onto IW `9ae1241f1` (`TwoRunSystemSsbs` / `TwoRunSystemSb`).
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.CT2Envelope
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
open CertiFFI.Grades
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.CT1Lift
set_option autoImplicit false

/-! ## 1. R0: Caller-saved GPR scrub (`x1..x18`) -> `CT2_R0_Spec` residue agreement -/

/-- Caller-saved scratch GPRs scrubbed by an AArch64 CT2 envelope: `x1..x18` (all 18 non-`x0`
caller-saved GPRs; `x8, x16, x17, x18` are explicitly included per CT2.R0). -/
def callerScratchLocs : List Loc :=
  ((List.finRange 31).filter (fun i => 1 ≤ i.val ∧ i.val ≤ 18)).map Loc.gpr

/-- Every location in `allGprLocs` is either `calleeSavedLocs`, `x0`, or in `callerScratchLocs`. -/
theorem allGprLocs_partition :
    allGprLocs.all (fun l =>
      decide (l ∈ calleeSavedLocs) ||
      decide (l = Loc.gpr ⟨0, by omega⟩) ||
      decide (l ∈ callerScratchLocs)) = true := by
  decide +kernel

/-- Helper: if two register files agree on GPR `i`, then `Loc.copy (Loc.gpr i) r₁ r₂ = r₂`. -/
private theorem loc_copy_gpr_eq {r₁ r₂ : Regs} {i : Fin 31}
    (h : r₁.gpr[i] = r₂.gpr[i]) : (Loc.gpr i).copy r₁ r₂ = r₂ := by
  simp only [Loc.copy, h]
  have hg : r₂.gpr.set i.val r₂.gpr[i] i.isLt = r₂.gpr := by
    ext j hj
    by_cases hji : i.val = j
    · subst hji; simp
    · simp
  rw [hg]

/-- If two final register files agree on `x0` and both have zeroed all `callerScratchLocs`
(`x1..x18`), then they agree on every location in `residueGprSpec pol` for ANY `ResiduePolicy`. -/
theorem agree_residueGprSpec_of_scrub (pol : ResiduePolicy) (r₁ r₂ : Regs)
    (hx0 : r₁.gpr[0] = r₂.gpr[0])
    (hscrub : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 →
      r₁.gpr[i] = 0#64 ∧ r₂.gpr[i] = 0#64) :
    Agree (residueGprSpec pol) r₁ r₂ := by
  intro l hl
  unfold residueGprSpec at hl
  rw [List.mem_filter] at hl
  obtain ⟨hall, hnot⟩ := hl
  have hpart := List.all_eq_true.mp allGprLocs_partition l hall
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hpart
  simp only [decide_eq_true_eq] at hnot
  rcases hpart with (hcal | hx0l) | hscr
  · exact False.elim (hnot.1 hcal)
  · subst hx0l
    exact loc_copy_gpr_eq hx0
  · unfold callerScratchLocs at hscr
    rw [List.mem_map] at hscr
    obtain ⟨i, hi, rfl⟩ := hscr
    rw [List.mem_filter] at hi
    have hbounds := of_decide_eq_true hi.2
    obtain ⟨h1, h2⟩ := hscrub i hbounds.1 hbounds.2
    exact loc_copy_gpr_eq (h1.trans h2.symm)

/-- If `pol.pubArgRegs ⊆ x0..x18` (e.g., standard AAPCS64 arguments `x0..x7`), then `x0`
agreement + `x1..x18` zero-scrub also covers `pol.pubArgRegs`. -/
theorem agree_pubArgRegs_of_scrub (pol : ResiduePolicy) (r₁ r₂ : Regs)
    (hargs : ∀ l ∈ pol.pubArgRegs, l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs)
    (hx0 : r₁.gpr[0] = r₂.gpr[0])
    (hscrub : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 →
      r₁.gpr[i] = 0#64 ∧ r₂.gpr[i] = 0#64) :
    Agree pol.pubArgRegs r₁ r₂ := by
  intro l hl
  rcases hargs l hl with rfl | hscr
  · exact loc_copy_gpr_eq hx0
  · unfold callerScratchLocs at hscr
    rw [List.mem_map] at hscr
    obtain ⟨i, hi, rfl⟩ := hscr
    rw [List.mem_filter] at hi
    have hbounds := of_decide_eq_true hi.2
    obtain ⟨h1, h2⟩ := hscrub i hbounds.1 hbounds.2
    exact loc_copy_gpr_eq (h1.trans h2.symm)

/-- Combine `Agree` over two location lists. -/
theorem agree_append {xs ys : List Loc} {r₁ r₂ : Regs}
    (hx : Agree xs r₁ r₂) (hy : Agree ys r₁ r₂) : Agree (xs ++ ys) r₁ r₂ := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact hx l h
  · exact hy l h

/-! ## 2. R1: Constant NZCV scrub (`subs xzr, xzr, xzr` or `msr nzcv, xzr`) -/

/-- If both runs set NZCV to the same architectural constant `(n, z, c, v)` (e.g., `(0,1,1,0)`
from `subs xzr, xzr, xzr` or `(0,0,0,0)` from `msr nzcv, xzr`), then `Agree nzcvLocs` holds. -/
theorem agree_nzcv_of_const {r₁ r₂ : Regs} {n z c v : BitVec 1}
    (h₁ : r₁.PSTATE.N = n ∧ r₁.PSTATE.Z = z ∧ r₁.PSTATE.C = c ∧ r₁.PSTATE.V = v)
    (h₂ : r₂.PSTATE.N = n ∧ r₂.PSTATE.Z = z ∧ r₂.PSTATE.C = c ∧ r₂.PSTATE.V = v) :
    Agree nzcvLocs r₁ r₂ := by
  intro l hl
  unfold nzcvLocs at hl
  obtain rfl := List.mem_singleton.mp hl
  have hN : r₁.PSTATE.N = r₂.PSTATE.N := h₁.1.trans h₂.1.symm
  have hZ : r₁.PSTATE.Z = r₂.PSTATE.Z := h₁.2.1.trans h₂.2.1.symm
  have hC : r₁.PSTATE.C = r₂.PSTATE.C := h₁.2.2.1.trans h₂.2.2.1.symm
  have hV : r₁.PSTATE.V = r₂.PSTATE.V := h₁.2.2.2.trans h₂.2.2.2.symm
  simp only [Loc.copy, hN, hZ, hC, hV]

/-! ## 3. R2: Fixed-depth stack scrub (`m` × 16-byte zero pairs) -> `CT2_R2_Spec` -/

/-- Single 16-byte zero-pair write at physical address `base` (models `stp xzr, xzr, [x1], #16`). -/
def ZeroPair16 (base : Nat) (s₁ s₂ : State) : Prop :=
  (∀ pa, base ≤ pa → pa < base + 16 → s₂.mem.get? pa = some 0#8) ∧
  (∀ pa, ¬(base ≤ pa ∧ pa < base + 16) → s₂.mem.get? pa = s₁.mem.get? pa)

/-- Inductive `k`-iteration 16-byte stack scrub loop at `base` (e.g., `k = 256` -> 4096B). -/
inductive ZeroPairLoop : Nat → Nat → State → State → Prop
  | zero (base : Nat) (s : State) : ZeroPairLoop 0 base s s
  | step {k base : Nat} {s₀ s₁ s₂ : State} :
      ZeroPair16 base s₀ s₁ →
      ZeroPairLoop k (base + 16) s₁ s₂ →
      ZeroPairLoop (k + 1) base s₀ s₂

/-- Soundness of the fixed-depth stack scrub loop: every byte in `[base, base + 16*k)` is
`some 0#8` and every byte outside `[base, base + 16*k)` is preserved unchanged. -/
theorem zeroPairLoop_sound :
    ∀ {k base : Nat} {s₀ s₁ : State}, ZeroPairLoop k base s₀ s₁ →
      (∀ pa, base ≤ pa → pa < base + 16 * k → s₁.mem.get? pa = some 0#8) ∧
      (∀ pa, ¬(base ≤ pa ∧ pa < base + 16 * k) → s₁.mem.get? pa = s₀.mem.get? pa)
  | 0, base, s₀, _, .zero _ _ =>
    ⟨fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | k + 1, base, s₀, s₂, .step hpair hrest => by
    obtain ⟨hzero, hkeep⟩ := zeroPairLoop_sound hrest
    constructor
    · intro pa hlo hhi
      by_cases hfirst : pa < base + 16
      · have hout : ¬(base + 16 ≤ pa ∧ pa < base + 16 + 16 * k) := by omega
        rw [hkeep pa hout]
        exact hpair.1 pa hlo hfirst
      · exact hzero pa (by omega) (by omega)
    · intro pa hout
      have hout1 : ¬(base + 16 ≤ pa ∧ pa < base + 16 + 16 * k) := by omega
      have hout0 : ¬(base ≤ pa ∧ pa < base + 16) := by omega
      rw [hkeep pa hout1, hpair.2 pa hout0]

/-- Single 8-byte zero slot write (models `str xzr, [sp, #16]` clearing the saved DIT slot). -/
def ZeroSlot8 (base : Nat) (s₁ s₂ : State) : Prop :=
  (∀ pa, base ≤ pa → pa < base + 8 → s₂.mem.get? pa = some 0#8) ∧
  (∀ pa, ¬(base ≤ pa ∧ pa < base + 8) → s₂.mem.get? pa = s₁.mem.get? pa)

/-- Composed stack-scrub + saved-DIT-slot scrub: `k` × 16-byte zero pairs at `stackBase`
followed by an 8-byte zero write at `slotBase` leaves every byte in
`[stackBase, stackBase + 16*k) ∪ [slotBase, slotBase + 8)` equal to `some 0#8` and preserves
every byte outside that union. -/
theorem zeroPairLoop_then_zeroSlot8 {k stackBase slotBase : Nat} {s₀ s₁ s₂ : State}
    (hloop : ZeroPairLoop k stackBase s₀ s₁)
    (hslot : ZeroSlot8 slotBase s₁ s₂) :
    (∀ pa, (stackBase ≤ pa ∧ pa < stackBase + 16 * k) ∨
        (slotBase ≤ pa ∧ pa < slotBase + 8) → s₂.mem.get? pa = some 0#8) ∧
    (∀ pa, ¬((stackBase ≤ pa ∧ pa < stackBase + 16 * k) ∨
        (slotBase ≤ pa ∧ pa < slotBase + 8)) → s₂.mem.get? pa = s₀.mem.get? pa) := by
  obtain ⟨hzero, hkeep⟩ := zeroPairLoop_sound hloop
  constructor
  · intro pa hin
    by_cases hsl : slotBase ≤ pa ∧ pa < slotBase + 8
    · exact hslot.1 pa hsl.1 hsl.2
    · rcases hin with hst | hbad
      · rw [hslot.2 pa hsl]
        exact hzero pa hst.1 hst.2
      · exact False.elim (hsl hbad)
  · intro pa hout
    have hnsl : ¬(slotBase ≤ pa ∧ pa < slotBase + 8) := fun h => hout (Or.inr h)
    have hnst : ¬(stackBase ≤ pa ∧ pa < stackBase + 16 * k) := fun h => hout (Or.inl h)
    rw [hslot.2 pa hnsl, hkeep pa hnst]

/-- Concrete 4096-byte (`256 × 16B`) stack scrub specialization matching `S_MAX = 4096`. -/
theorem zeroPairLoop_4096_then_zeroSlot8 {stackBase slotBase : Nat} {s₀ s₁ s₂ : State}
    (hloop : ZeroPairLoop 256 stackBase s₀ s₁)
    (hslot : ZeroSlot8 slotBase s₁ s₂) :
    (∀ pa, (stackBase ≤ pa ∧ pa < stackBase + 4096) ∨
        (slotBase ≤ pa ∧ pa < slotBase + 8) → s₂.mem.get? pa = some 0#8) ∧
    (∀ pa, ¬((stackBase ≤ pa ∧ pa < stackBase + 4096) ∨
        (slotBase ≤ pa ∧ pa < slotBase + 8)) → s₂.mem.get? pa = s₀.mem.get? pa) := by
  simpa using zeroPairLoop_then_zeroSlot8 hloop hslot

/-- General R2 discharge: if every non-output written byte falls inside either a zero-scrubbed
region (`scrubbed`, where both post-states hold `some 0#8`) or a public-equal written region
(`pubWritten`, e.g., caller frame-save `[SP - 32, SP - 16)` holding public `x29`/`x30`, where
`t₁.mem.get? pa = t₂.mem.get? pa`), then R2's memory-residue clause holds for every `pa`. -/
theorem r2_mem_of_scrubbed_or_pub
    {t₁ t₂ s₁ s₂ : State} {obs₁ obs₂ : TraceObs} {declOut : Nat → Prop}
    {scrubbed pubWritten : Nat → Prop}
    (hbound₁ : ∀ pa, writtenPA obs₁ pa → ¬ declOut pa → scrubbed pa ∨ pubWritten pa)
    (hbound₂ : ∀ pa, writtenPA obs₂ pa → ¬ declOut pa → scrubbed pa ∨ pubWritten pa)
    (hzero : ∀ pa, scrubbed pa → t₁.mem.get? pa = some 0#8 ∧ t₂.mem.get? pa = some 0#8)
    (hpub : ∀ pa, pubWritten pa → t₁.mem.get? pa = t₂.mem.get? pa) :
    ∀ pa : Nat, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ declOut pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa) := by
  intro pa hw hnd
  rcases hw.elim (fun h => hbound₁ pa h hnd) (fun h => hbound₂ pa h hnd) with hsc | hpw
  · obtain ⟨z1, z2⟩ := hzero pa hsc
    exact Or.inl (z1.trans z2.symm)
  · exact Or.inl (hpub pa hpw)

/-- Special case of `r2_mem_of_scrubbed_or_pub` when every non-output written byte is zeroed. -/
theorem r2_mem_of_scrubbed_region
    {t₁ t₂ s₁ s₂ : State} {obs₁ obs₂ : TraceObs} {declOut : Nat → Prop}
    {scrubbed : Nat → Prop}
    (hbound₁ : ∀ pa, writtenPA obs₁ pa → ¬ declOut pa → scrubbed pa)
    (hbound₂ : ∀ pa, writtenPA obs₂ pa → ¬ declOut pa → scrubbed pa)
    (hzero : ∀ pa, scrubbed pa → t₁.mem.get? pa = some 0#8 ∧ t₂.mem.get? pa = some 0#8) :
    ∀ pa : Nat, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ declOut pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa) :=
  r2_mem_of_scrubbed_or_pub
    (pubWritten := fun _ => False)
    (fun pa hw hnd => Or.inl (hbound₁ pa hw hnd))
    (fun pa hw hnd => Or.inl (hbound₂ pa hw hnd))
    hzero
    (fun _ h => False.elim h)

/-- Canonical state-dependent scrubbed region for a 42-word 4096B+32B envelope frame:
`[SP - 4128, SP - 32)` (4096B stack scrub) `∪` `[SP - 16, SP - 8)` (8B saved-DIT slot). -/
def envelopeScrubbed (s : State) (pa : Nat) : Prop :=
  let sp := s.regs.SP_EL0.toNat
  (sp - 4128 ≤ pa ∧ pa < sp - 32) ∨ (sp - 16 ≤ pa ∧ pa < sp - 8)

/-- Canonical state-dependent public-equal frame-save region written by
`stp x29, x30, [sp, #-32]!` and reloaded by `ldp x29, x30, [sp], #32`: `[SP - 32, SP - 16)`.
These 16 bytes hold caller `x29`/`x30` (public under AAPCS64/CT0) rather than `0#8`. -/
def envelopeFrameSave (s : State) (pa : Nat) : Prop :=
  let sp := s.regs.SP_EL0.toNat
  sp - 32 ≤ pa ∧ pa < sp - 16

/-- Whenever `SP_EL0 ∈ pub`, low-equivalent states share identical `SP_EL0`. -/
theorem sp_eq_of_lowEq {pub : List Loc} {pubMem : Nat → Prop} {s₁ s₂ : State}
    (hsp : Loc.field .SP_EL0 ∈ pub)
    (hlow : LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂) :
    s₁.regs.SP_EL0 = s₂.regs.SP_EL0 := by
  have hreg : Agree pub s₁.regs s₂.regs := hlow.2.1.1
  have h1 := hreg (.field .SP_EL0) hsp
  have h2 := congrArg (fun r => r.SP_EL0) h1
  simpa [Loc.copy] using h2

/-- `envelopeScrubbed` is invariant across low-equivalent states whenever `SP_EL0 ∈ pub`. -/
theorem envelopeScrubbed_lowEq {pub : List Loc} {pubMem : Nat → Prop} {s₁ s₂ : State}
    (hsp : Loc.field .SP_EL0 ∈ pub)
    (hlow : LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂) :
    ∀ pa, envelopeScrubbed s₁ pa ↔ envelopeScrubbed s₂ pa := by
  have heq := sp_eq_of_lowEq hsp hlow
  intro pa
  simp only [envelopeScrubbed, heq]

/-- `envelopeFrameSave` is invariant across low-equivalent states whenever `SP_EL0 ∈ pub`. -/
theorem envelopeFrameSave_lowEq {pub : List Loc} {pubMem : Nat → Prop} {s₁ s₂ : State}
    (hsp : Loc.field .SP_EL0 ∈ pub)
    (hlow : LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂) :
    ∀ pa, envelopeFrameSave s₁ pa ↔ envelopeFrameSave s₂ pa := by
  have heq := sp_eq_of_lowEq hsp hlow
  intro pa
  simp only [envelopeFrameSave, heq]

/-- Under `4096 + 32 ≤ SP_EL0`, the zero-scrubbed region and caller frame-save bytes are
pairwise disjoint (`[SP-4128, SP-32)` | `[SP-32, SP-16)` | `[SP-16, SP-8)`). -/
theorem envelopeScrubbed_disjoint_frameSave {s : State}
    (hroom : 4096 + 32 ≤ s.regs.SP_EL0.toNat) :
    ∀ pa, ¬(envelopeScrubbed s pa ∧ envelopeFrameSave s pa) := by
  intro pa ⟨hsc, hfs⟩
  unfold envelopeScrubbed at hsc
  unfold envelopeFrameSave at hfs
  omega

/-! ## 4. Abstract SSBS/SB envelope hooks (IW v0.15 compatible; instantiated by IW `9ae1241f1`) -/

/-- Abstract hardware step hooks for `MSR SSBS, #imm` and `SB` (instantiated from
`IsaWitness.Release.Export.TwoRunSystemSsbs` and `TwoRunSystemSb` once repinned to IW v0.16). -/
structure SpecBarrierHooks (step : StepRel) where
  ssbsSetZero : ∀ s t, step s t → s.regs.PSTATE.SSBS = 1#1 → t.regs.PSTATE.SSBS = 0#1 → Prop
  ssbsSetOne : ∀ s t, step s t → s.regs.PSTATE.SSBS = 0#1 → t.regs.PSTATE.SSBS = 1#1 → Prop
  sbBarrier : ∀ s t, step s t → t.regs._PC = s.regs._PC + 4#64 → Prop

/-- Caller entry precondition `X_env` for a CT2 envelope (records caller `SSBS = 1` per R1/R2
LOW-2, 16-byte stack alignment with `4096 + 32` headroom, and `FEAT_DIT`/`FEAT_SSBS`/`FEAT_SB`). -/
structure EnvelopeEntry (s : State) : Prop where
  spAligned : s.regs.SP_EL0.toNat % 16 = 0
  spRoom : 4096 + 32 ≤ s.regs.SP_EL0.toNat
  callerSsbsOne : s.regs.PSTATE.SSBS = 1#1
  featDit : featureAt s.regs .FEAT_DIT = true
  featSsbs : featureAt s.regs .FEAT_SSBS = true
  featSb : featureAt s.regs .FEAT_SB = true

/-- Envelope postcondition: restores caller `PSTATE.DIT`, restores caller `PSTATE.SSBS = 1`,
restores callee-saved registers, zeroes `x1..x18`, sets constant NZCV, and zeroes the scrubbed
stack + frame slot region. -/
structure EnvelopePost (scrubbed : Nat → Prop) (n z c v : BitVec 1) (s t : State) : Prop where
  ditRestored : t.regs.PSTATE.DIT = s.regs.PSTATE.DIT
  ssbsRestored : t.regs.PSTATE.SSBS = 1#1
  calleeSaved : Agree calleeSavedLocs s.regs t.regs
  scratchZero : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 → t.regs.gpr[i] = 0#64
  nzcvConst : t.regs.PSTATE.N = n ∧ t.regs.PSTATE.Z = z ∧
    t.regs.PSTATE.C = c ∧ t.regs.PSTATE.V = v
  memZeroed : ∀ pa, scrubbed pa → t.mem.get? pa = some 0#8

/-! ## 5. Complete CT2 R0–R4 master lifts (`ct2_r4_{spec,g,v4,v5}_of_envelope`) -/

/-- Master lift from a zero-alloc, stack-bounded CT0+CT1 kernel wrapped in a scrubbing envelope
to canonical `CT2_R4_Spec` (all 5 levels R0, R1, R2, R3-vacuous, R4-vacuous).
Both `scrubbed` and `pubWritten` (e.g., caller frame-save `[SP - 32, SP - 16)`) are
state-dependent predicates parameterized by the entry state `s`. -/
theorem ct2_r4_spec_of_envelope
    {fns : List Listing.Text} {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop} {retPC : BitVec 64} {pol : ResiduePolicy}
    {scrubbed pubWritten : State → Nat → Prop} {nF zF cF vF : BitVec 1}
    (hct0 : CT0Return step pub pubMem inv retPC)
    (hcert : CT1KernelCert fns)
    (hunch : pol.unchangedOutRegs = [])
    (hargs : ∀ l ∈ pol.pubArgRegs, l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs)
    (hscrubLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, scrubbed s₁ pa ↔ scrubbed s₂ pa)
    (hpubWLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, pubWritten s₁ pa ↔ pubWritten s₂ pa)
    (hpost : ∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      EnvelopePost (scrubbed s) nF zF cF vF s t)
    (hx0Pub : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      t₁.regs.gpr[0] = t₂.regs.gpr[0])
    (hwriteBound : ∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      ∀ pa, writtenPA obs pa → ¬ pol.declSecretOutMem pa →
        scrubbed s pa ∨ pubWritten s pa)
    (hpubWrittenEq : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      ∀ pa, pubWritten s₁ pa → t₁.mem.get? pa = t₂.mem.get? pa)
    (hobsImg : ∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      ∀ c ∈ obs, ∃ w, lookupWord (kernelImagePairs fns) c.1 = some w) :
    CT2_R4_Spec (kernelImagePairs fns) step pub pubMem inv retPC pol := by
  have hr0 : CT2_R0_Spec step pub pubMem inv retPC pol := by
    refine ⟨hct0, ?_, ?_⟩
    · intro n s t obs hs hrun
      refine ⟨(hpost n s t obs hs hrun).calleeSaved, ?_⟩
      rw [hunch]; intro l hl; cases hl
    · intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂
      have hp₁ := hpost n₁ s₁ t₁ obs₁ hs₁ hr₁
      have hp₂ := hpost n₂ s₂ t₂ obs₂ hs₂ hr₂
      have hx0 := hx0Pub n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂
      have hsc : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 →
          t₁.regs.gpr[i] = 0#64 ∧ t₂.regs.gpr[i] = 0#64 :=
        fun i h1 h2 => ⟨hp₁.scratchZero i h1 h2, hp₂.scratchZero i h1 h2⟩
      exact agree_append
        (agree_residueGprSpec_of_scrub pol t₁.regs t₂.regs hx0 hsc)
        (agree_pubArgRegs_of_scrub pol t₁.regs t₂.regs hargs hx0 hsc)
  have hr1 : CT2_R1_Spec step pub pubMem inv retPC pol := by
    refine ⟨hr0, ?_⟩
    intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ _ hr₁ hr₂
    exact agree_nzcv_of_const
      (hpost n₁ s₁ t₁ obs₁ hs₁ hr₁).nzcvConst
      (hpost n₂ s₂ t₂ obs₂ hs₂ hr₂).nzcvConst
  have hr2 : CT2_R2_Spec step pub pubMem inv retPC pol := by
    refine ⟨hr1, ?_⟩
    intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂
    have hp₁ := hpost n₁ s₁ t₁ obs₁ hs₁ hr₁
    have hp₂ := hpost n₂ s₂ t₂ obs₂ hs₂ hr₂
    have hscEq := hscrubLow s₁ s₂ hs₁ hs₂ hlow
    have hpwEq := hpubWLow s₁ s₂ hs₁ hs₂ hlow
    exact r2_mem_of_scrubbed_or_pub
      (hwriteBound n₁ s₁ t₁ obs₁ hs₁ hr₁)
      (fun pa hw hnd =>
        (hwriteBound n₂ s₂ t₂ obs₂ hs₂ hr₂ pa hw hnd).elim
          (fun h => Or.inl ((hscEq pa).mpr h))
          (fun h => Or.inr ((hpwEq pa).mpr h)))
      (fun pa hsc => ⟨hp₁.memZeroed pa hsc, hp₂.memZeroed pa ((hscEq pa).mp hsc)⟩)
      (hpubWrittenEq n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂)
  have hr3 : CT2_R3_Spec (kernelImagePairs fns) step pub pubMem inv retPC pol := by
    refine ⟨hr2, ?_⟩
    intro _ _ _ _ _ _ obs₁ obs₂ _ _ _ _ _ hfp
    rcases hfp with h1 | h2
    · exact False.elim (hcert.not_runUsesFpSimd h1)
    · exact False.elim (hcert.not_runUsesFpSimd h2)
  refine ⟨hr3, Or.inl ?_⟩
  intro n s t obs hs hrun
  exact hcert.runNoSveSme_of_obs (hobsImg n s t obs hs hrun)

/-- Every halting run `RunToHalt` is a `RunNBeforeHalt` prefix. -/
theorem runToHalt_to_runNBeforeHalt {step : StepRel} {halt : State → Prop} :
    ∀ {n s t obs}, RunToHalt step halt n s t obs → RunNBeforeHalt step halt n s t obs
  | _, _, _, _, .done _ => .zero _
  | _, _, _, _, .step hnh hs hrest => .succ hnh hs (runToHalt_to_runNBeforeHalt hrest)

/-- Master lift to canonical `CT2_R4_G` (HIGH-E/F + MED-2/5 closed, using `isSveSmeWordV2` and
finite declared output `MemRegion`s, with state-dependent `scrubbed` and `pubWritten`). -/
theorem ct2_r4_g_of_envelope
    {fns : List Listing.Text} {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop} {retPC : BitVec 64}
    {pol : ResiduePolicy} {outRegions : List MemRegion}
    {scrubbed pubWritten : State → Nat → Prop} {nF zF cF vF : BitVec 1}
    (hct0g : CT0G step pub pubMem inv retPC)
    (himg : ImageBound (kernelImagePairs fns) pubMem inv step retPC)
    (hwf : ResiduePolicy.WellFormed pol outRegions)
    (hcert : CT1KernelCert fns)
    (hunch : pol.unchangedOutRegs = [])
    (hargs : ∀ l ∈ pol.pubArgRegs, l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs)
    (hscrubLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, scrubbed s₁ pa ↔ scrubbed s₂ pa)
    (hpubWLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, pubWritten s₁ pa ↔ pubWritten s₂ pa)
    (hpost : ∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      EnvelopePost (scrubbed s) nF zF cF vF s t)
    (hx0Pub : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      t₁.regs.gpr[0] = t₂.regs.gpr[0])
    (hwriteBound : ∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      ∀ pa, writtenPA obs pa → ¬ pol.declSecretOutMem pa →
        scrubbed s pa ∨ pubWritten s pa)
    (hpubWrittenEq : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      ∀ pa, pubWritten s₁ pa → t₁.mem.get? pa = t₂.mem.get? pa) :
    CT2_R4_G (kernelImagePairs fns) step pub pubMem inv retPC pol outRegions := by
  have hobsImg : ∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      ∀ c ∈ obs, ∃ w, lookupWord (kernelImagePairs fns) c.1 = some w := by
    intro n s t obs hs hrun
    exact (himg.2 n s t obs hs (runToHalt_to_runNBeforeHalt hrun)).2.1
  have hr4spec := ct2_r4_spec_of_envelope hct0g.2 hcert hunch hargs hscrubLow hpubWLow
    hpost hx0Pub hwriteBound hpubWrittenEq hobsImg
  have hr3spec := hr4spec.1
  have hr2spec := hr3spec.1
  have hr1spec := hr2spec.1
  have hr0spec := hr1spec.1
  have hr0g : CT2_R0_G (kernelImagePairs fns) step pub pubMem inv retPC pol outRegions :=
    ⟨hct0g, himg, hwf, hr0spec⟩
  have hr1g : CT2_R1_G (kernelImagePairs fns) step pub pubMem inv retPC pol outRegions :=
    ⟨hr0g, hr1spec⟩
  have hr2g : CT2_R2_G (kernelImagePairs fns) step pub pubMem inv retPC pol outRegions :=
    ⟨hr1g, hr2spec⟩
  have hr3g : CT2_R3_G (kernelImagePairs fns) step pub pubMem inv retPC pol outRegions :=
    ⟨hr2g, hr3spec⟩
  refine ⟨hr3g, Or.inl ?_⟩
  intro n s t obs hs hrun
  exact hcert.runNoSveSmeV2_of_obs (hobsImg n s t obs hs hrun)

/-- Every `RunToReturn` is a `RunNBeforeHalt` prefix (stopping at `ReturnFrom entry`). -/
theorem runToReturn_to_runNBeforeHalt {step : StepRel} {img : List (BitVec 64 × BitVec 32)}
    {entry : State} :
    ∀ {n s t obs}, RunToReturn step img entry n s t obs →
      RunNBeforeHalt step (ReturnFrom entry) n s t obs
  | _, _, _, _, .ret hnh _ _ hs _ => .succ hnh hs (.zero _)
  | _, _, _, _, .step hnh hs _ hrest => .succ hnh hs (runToReturn_to_runNBeforeHalt hrest)

/-- Master lift to canonical `CT2_R4_V4` (HIGH-P `RunToReturn` + `x30 ∉ img`, HIGH-N
`ImageBoundV3`, MED-12 bounded `WellFormedV2`, state-dependent `scrubbed` & `pubWritten`). -/
theorem ct2_r4_v4_of_envelope
    {fns : List Listing.Text} {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop}
    {pol : ResiduePolicy} {outRegions : List MemRegion}
    {scrubbed pubWritten : State → Nat → Prop} {nF zF cF vF : BitVec 1}
    (hct0v4 : CT0V4 (kernelImagePairs fns) step pub pubMem inv)
    (himg : ImageBoundV3 (kernelImagePairs fns) pubMem inv step)
    (hwf : ResiduePolicy.WellFormedV2 pol outRegions)
    (hcert : CT1KernelCert fns)
    (hunch : pol.unchangedOutRegs = [])
    (hargs : ∀ l ∈ pol.pubArgRegs, l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs)
    (hscrubLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, scrubbed s₁ pa ↔ scrubbed s₂ pa)
    (hpubWLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, pubWritten s₁ pa ↔ pubWritten s₂ pa)
    (hpost : ∀ n s t obs, inv s → RunToReturn step (kernelImagePairs fns) s n s t obs →
      EnvelopePost (scrubbed s) nF zF cF vF s t)
    (hx0Pub : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToReturn step (kernelImagePairs fns) s₁ n₁ s₁ t₁ obs₁ →
      RunToReturn step (kernelImagePairs fns) s₂ n₂ s₂ t₂ obs₂ →
      t₁.regs.gpr[0] = t₂.regs.gpr[0])
    (hwriteBound : ∀ n s t obs, inv s → RunToReturn step (kernelImagePairs fns) s n s t obs →
      ∀ pa, writtenPA obs pa → ¬ pol.declSecretOutMem pa →
        scrubbed s pa ∨ pubWritten s pa)
    (hpubWrittenEq : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToReturn step (kernelImagePairs fns) s₁ n₁ s₁ t₁ obs₁ →
      RunToReturn step (kernelImagePairs fns) s₂ n₂ s₂ t₂ obs₂ →
      ∀ pa, pubWritten s₁ pa → t₁.mem.get? pa = t₂.mem.get? pa) :
    CT2_R4_V4 (kernelImagePairs fns) step pub pubMem inv pol outRegions := by
  have hr0 : CT2_R0_V4 (kernelImagePairs fns) step pub pubMem inv pol outRegions := by
    refine ⟨hct0v4, himg, hwf, ?_, ?_⟩
    · intro n s t obs hs hrun
      refine ⟨(hpost n s t obs hs hrun).calleeSaved, ?_⟩
      rw [hunch]; intro l hl; cases hl
    · intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂
      have hp₁ := hpost n₁ s₁ t₁ obs₁ hs₁ hr₁
      have hp₂ := hpost n₂ s₂ t₂ obs₂ hs₂ hr₂
      have hx0 := hx0Pub n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂
      have hsc : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 →
          t₁.regs.gpr[i] = 0#64 ∧ t₂.regs.gpr[i] = 0#64 :=
        fun i h1 h2 => ⟨hp₁.scratchZero i h1 h2, hp₂.scratchZero i h1 h2⟩
      exact agree_append
        (agree_residueGprSpec_of_scrub pol t₁.regs t₂.regs hx0 hsc)
        (agree_pubArgRegs_of_scrub pol t₁.regs t₂.regs hargs hx0 hsc)
  have hr1 : CT2_R1_V4 (kernelImagePairs fns) step pub pubMem inv pol outRegions := by
    refine ⟨hr0, ?_⟩
    intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ _ hr₁ hr₂
    exact agree_nzcv_of_const
      (hpost n₁ s₁ t₁ obs₁ hs₁ hr₁).nzcvConst
      (hpost n₂ s₂ t₂ obs₂ hs₂ hr₂).nzcvConst
  have hr2 : CT2_R2_V4 (kernelImagePairs fns) step pub pubMem inv pol outRegions := by
    refine ⟨hr1, ?_⟩
    intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂
    have hp₁ := hpost n₁ s₁ t₁ obs₁ hs₁ hr₁
    have hp₂ := hpost n₂ s₂ t₂ obs₂ hs₂ hr₂
    have hscEq := hscrubLow s₁ s₂ hs₁ hs₂ hlow
    have hpwEq := hpubWLow s₁ s₂ hs₁ hs₂ hlow
    exact r2_mem_of_scrubbed_or_pub
      (hwriteBound n₁ s₁ t₁ obs₁ hs₁ hr₁)
      (fun pa hw hnd =>
        (hwriteBound n₂ s₂ t₂ obs₂ hs₂ hr₂ pa hw hnd).elim
          (fun h => Or.inl ((hscEq pa).mpr h))
          (fun h => Or.inr ((hpwEq pa).mpr h)))
      (fun pa hsc => ⟨hp₁.memZeroed pa hsc, hp₂.memZeroed pa ((hscEq pa).mp hsc)⟩)
      (hpubWrittenEq n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hs₁ hs₂ hlow hr₁ hr₂)
  have hr3 : CT2_R3_V4 (kernelImagePairs fns) step pub pubMem inv pol outRegions := by
    refine ⟨hr2, ?_⟩
    intro _ _ _ _ _ _ obs₁ obs₂ _ _ _ _ _ hfp
    rcases hfp with h1 | h2
    · exact False.elim (hcert.not_runUsesFpSimd h1)
    · exact False.elim (hcert.not_runUsesFpSimd h2)
  refine ⟨hr3, Or.inl ?_⟩
  intro n s t obs hs hrun
  have hobsImg := (himg.2 n s t obs hs (runToReturn_to_runNBeforeHalt hrun)).2.1
  exact hcert.runNoSveSmeV2_of_obs hobsImg

/-- Master lift to canonical `CT2_R4_V5` (strongest CT2 grade: HIGH-Q `∀-liveness` via `CT0V5`
+ `CT2_R4_V4`, with state-dependent `scrubbed` and `pubWritten`). -/
theorem ct2_r4_v5_of_envelope
    {fns : List Listing.Text} {step : StepRel} {pub : List Loc} {pubMem : Nat → Prop}
    {inv : State → Prop}
    {pol : ResiduePolicy} {outRegions : List MemRegion}
    {scrubbed pubWritten : State → Nat → Prop} {nF zF cF vF : BitVec 1}
    (hct0v5 : CT0V5 (kernelImagePairs fns) step pub pubMem inv)
    (himg : ImageBoundV3 (kernelImagePairs fns) pubMem inv step)
    (hwf : ResiduePolicy.WellFormedV2 pol outRegions)
    (hcert : CT1KernelCert fns)
    (hunch : pol.unchangedOutRegs = [])
    (hargs : ∀ l ∈ pol.pubArgRegs, l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs)
    (hscrubLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, scrubbed s₁ pa ↔ scrubbed s₂ pa)
    (hpubWLow : ∀ s₁ s₂, inv s₁ → inv s₂ →
      LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      ∀ pa, pubWritten s₁ pa ↔ pubWritten s₂ pa)
    (hpost : ∀ n s t obs, inv s → RunToReturn step (kernelImagePairs fns) s n s t obs →
      EnvelopePost (scrubbed s) nF zF cF vF s t)
    (hx0Pub : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToReturn step (kernelImagePairs fns) s₁ n₁ s₁ t₁ obs₁ →
      RunToReturn step (kernelImagePairs fns) s₂ n₂ s₂ t₂ obs₂ →
      t₁.regs.gpr[0] = t₂.regs.gpr[0])
    (hwriteBound : ∀ n s t obs, inv s → RunToReturn step (kernelImagePairs fns) s n s t obs →
      ∀ pa, writtenPA obs pa → ¬ pol.declSecretOutMem pa →
        scrubbed s pa ∨ pubWritten s pa)
    (hpubWrittenEq : ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToReturn step (kernelImagePairs fns) s₁ n₁ s₁ t₁ obs₁ →
      RunToReturn step (kernelImagePairs fns) s₂ n₂ s₂ t₂ obs₂ →
      ∀ pa, pubWritten s₁ pa → t₁.mem.get? pa = t₂.mem.get? pa) :
    CT2_R4_V5 (kernelImagePairs fns) step pub pubMem inv pol outRegions :=
  ⟨hct0v5,
    ct2_r4_v4_of_envelope hct0v5.1 himg hwf hcert hunch hargs hscrubLow hpubWLow
      hpost hx0Pub hwriteBound hpubWrittenEq⟩

/-! ## 6. Concrete 8-phase envelope composition (`EnvelopePhases` -> `EnvelopePost`) -/

/-- Single GPR zero-scrub step (`orr xk, xzr, xzr`): zeroes `gpr[k]`, preserves every other GPR,
`SP_EL0`, `PSTATE`, and `mem`. -/
structure GprZeroStep (k : Fin 31) (s t : State) : Prop where
  zeroed : t.regs.gpr[k] = 0#64
  otherGpr : ∀ j : Fin 31, j ≠ k → t.regs.gpr[j] = s.regs.gpr[j]
  keepSp : t.regs.SP_EL0 = s.regs.SP_EL0
  keepPstate : t.regs.PSTATE = s.regs.PSTATE
  keepMem : t.mem = s.mem

/-- Inductive sequence of GPR zero-scrub steps over a list of register indices. -/
inductive GprZeroMask : List (Fin 31) → State → State → Prop
  | nil (s : State) : GprZeroMask [] s s
  | cons {k : Fin 31} {ks : List (Fin 31)} {s₀ s₁ s₂ : State} :
      GprZeroStep k s₀ s₁ → GprZeroMask ks s₁ s₂ → GprZeroMask (k :: ks) s₀ s₂

/-- Soundness of `GprZeroMask`: every register in `ks` is zeroed, every register outside `ks`
(e.g. `x0` and callee-saved `x19..x30`) is preserved, and `SP_EL0`, `PSTATE`, `mem` are kept. -/
theorem gprZeroMask_sound :
    ∀ {ks : List (Fin 31)} {s t : State}, GprZeroMask ks s t →
      (∀ i ∈ ks, t.regs.gpr[i] = 0#64) ∧
      (∀ j : Fin 31, j ∉ ks → t.regs.gpr[j] = s.regs.gpr[j]) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.PSTATE = s.regs.PSTATE ∧
      t.mem = s.mem
  | [], _, _, .nil _ => ⟨(fun _ h => by cases h), (fun _ _ => rfl), rfl, rfl, rfl⟩
  | k :: ks, _, _, .cons hst hrest => by
    obtain ⟨hz, hk, hsp, hps, hmem⟩ := gprZeroMask_sound hrest
    refine ⟨?_, ?_, hsp.trans hst.keepSp, hps.trans hst.keepPstate, hmem.trans hst.keepMem⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hmemKs
      · by_cases hin : i ∈ ks
        · exact hz i hin
        · rw [hk i hin, hst.zeroed]
      · exact hz i hmemKs
    · intro j hj
      have hne : j ≠ k := fun h => hj (h ▸ List.mem_cons_self)
      have hnot : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
      rw [hk j hnot, hst.otherGpr j hne]

/-- The 17 caller-saved scratch GPRs scrubbed before `subs xzr, xzr, xzr` and `ldr x16, [sp,#16]`:
`x1..x15, x17, x18` (leaving `x16` to reload and restore caller `PSTATE.DIT` before zeroing). -/
def envelopeScratchOrder17 : List (Fin 31) :=
  ((List.finRange 31).filter (fun i => 1 ≤ i.val ∧ i.val ≤ 18 ∧ i.val ≠ 16))

/-- Every `i ∈ [1..18]` is either `16` or in `envelopeScratchOrder17`. -/
theorem mem_envelopeScratchOrder17_or_16 (i : Fin 31) (h1 : 1 ≤ i.val) (h2 : i.val ≤ 18) :
    i = ⟨16, by omega⟩ ∨ i ∈ envelopeScratchOrder17 := by
  by_cases h16 : i.val = 16
  · left; exact Fin.ext h16
  · right
    unfold envelopeScratchOrder17
    rw [List.mem_filter]
    exact ⟨List.mem_finRange i, decide_eq_true ⟨h1, h2, h16⟩⟩

/-- Neither `x0` nor any callee-saved GPR (`x19..x30`) appears in `envelopeScratchOrder17`. -/
theorem not_mem_envelopeScratchOrder17_of_outside {j : Fin 31} (h : j.val = 0 ∨ 19 ≤ j.val) :
    j ∉ envelopeScratchOrder17 := by
  intro hm
  unfold envelopeScratchOrder17 at hm
  rw [List.mem_filter] at hm
  have hb := of_decide_eq_true hm.2
  omega

/-- Constant NZCV scrub step (`subs xzr, xzr, xzr`): sets `(N,Z,C,V) = (0,1,1,0)` and preserves
all GPRs, `SP_EL0`, `PSTATE.DIT`, `PSTATE.SSBS`, and `mem`. -/
structure SubsXzrStep (s t : State) : Prop where
  nzcv : t.regs.PSTATE.N = 0#1 ∧ t.regs.PSTATE.Z = 1#1 ∧
    t.regs.PSTATE.C = 1#1 ∧ t.regs.PSTATE.V = 0#1
  keepGpr : t.regs.gpr = s.regs.gpr
  keepSp : t.regs.SP_EL0 = s.regs.SP_EL0
  keepDit : t.regs.PSTATE.DIT = s.regs.PSTATE.DIT
  keepSsbs : t.regs.PSTATE.SSBS = s.regs.PSTATE.SSBS
  keepMem : t.mem = s.mem

/-- Helper: `Agree calleeSavedLocs r₁ r₂` from pointwise equality on `x19..x30` and `SP_EL0`. -/
theorem agree_calleeSavedLocs_of_eq {r₁ r₂ : Regs}
    (hgpr : ∀ i : Fin 31, 19 ≤ i.val → r₁.gpr[i] = r₂.gpr[i])
    (hsp : r₁.SP_EL0 = r₂.SP_EL0) :
    Agree calleeSavedLocs r₁ r₂ := by
  intro l hl
  have hpart : ∀ x ∈ calleeSavedLocs,
      x = Loc.field .SP_EL0 ∨ ∃ i : Fin 31, 19 ≤ i.val ∧ x = Loc.gpr i := by
    decide +kernel
  rcases hpart l hl with rfl | ⟨i, hi, rfl⟩
  · simp only [Loc.copy, hsp]
  · exact loc_copy_gpr_eq (hgpr i hi)

/-- Complete 8-phase trace decomposition of a 42-word CT2 scrubbing envelope:
1. Prologue: frame push, `mrs x16, dit`, save `x16` to `[slotBase, slotBase+8)`, `msr dit, #1`,
   `msr ssbs, #0`, `sb`.
2. Body: `DitPreserving` kernel call returning public status in `x0` while preserving callee-saved
   `x19..x28`, `x29`, `SP`, and saved-DIT slot.
3. R2 stack scrub: `ZeroPairLoop 256 stackBase` (4096 bytes) preserving `x0`, callee-saved regs.
4. R0 scratch scrub (1/2): `GprZeroMask envelopeScratchOrder17` (`x1..x15, x17, x18`).
5. R1 NZCV scrub: `SubsXzrStep` (`subs xzr, xzr, xzr` -> `0110`).
6. DIT restore + slot scrub: reload `x16`, `ZeroSlot8 slotBase`, `msr dit, x16`.
7. R0 scratch scrub (2/2): `GprZeroStep 16` (`orr x16, xzr, xzr`).
8. Epilogue: `msr ssbs, #1`, `sb`, frame pop (`ldp x29, x30, [sp], #32`), `ret`. -/
structure EnvelopePhases (stackBase slotBase : Nat) (s0 sExit : State) : Type where
  sDitSaved : State
  sDitSet : State
  sBodyOut : State
  sStackScrub : State
  sGpr17 : State
  sNzcv : State
  sSlotScrub : State
  sDitRestored : State
  sGpr16 : State
  -- Phase 1 & 6: DIT save, set 1, and restore via X16
  ditSave : CertiFFI.Card.Rules.Release.TwoRun.Dit.Retired (.save 16) s0 sDitSaved
  ditSet : CertiFFI.Card.Rules.Release.TwoRun.Dit.Retired (.setBit 1#1) sDitSaved sDitSet
  slotReload : sSlotScrub.regs.gpr[16] = sDitSaved.regs.gpr[16]
  ditRestore : CertiFFI.Card.Rules.Release.TwoRun.Dit.Retired (.restore 16) sSlotScrub sDitRestored
  -- Phase 3..7: R2 stack scrub -> R0 (17) -> R1 (NZCV) -> R2 slot scrub -> R0 (x16)
  stackScrub : ZeroPairLoop 256 stackBase sBodyOut sStackScrub
  gpr17Scrub : GprZeroMask envelopeScratchOrder17 sStackScrub sGpr17
  nzcvScrub : SubsXzrStep sGpr17 sNzcv
  slotScrub : ZeroSlot8 slotBase sNzcv sSlotScrub
  slotKeepOtherGpr : ∀ i : Fin 31, i ≠ ⟨16, by omega⟩ →
    sSlotScrub.regs.gpr[i] = sNzcv.regs.gpr[i]
  slotKeepNzcv : sSlotScrub.regs.PSTATE.N = sNzcv.regs.PSTATE.N ∧
    sSlotScrub.regs.PSTATE.Z = sNzcv.regs.PSTATE.Z ∧
    sSlotScrub.regs.PSTATE.C = sNzcv.regs.PSTATE.C ∧
    sSlotScrub.regs.PSTATE.V = sNzcv.regs.PSTATE.V
  ditRestoreKeepNzcv : sDitRestored.regs.PSTATE.N = sSlotScrub.regs.PSTATE.N ∧
    sDitRestored.regs.PSTATE.Z = sSlotScrub.regs.PSTATE.Z ∧
    sDitRestored.regs.PSTATE.C = sSlotScrub.regs.PSTATE.C ∧
    sDitRestored.regs.PSTATE.V = sSlotScrub.regs.PSTATE.V
  ditRestoreKeepGpr : sDitRestored.regs.gpr = sSlotScrub.regs.gpr
  ditRestoreKeepMem : sDitRestored.mem = sSlotScrub.mem
  gpr16Scrub : GprZeroStep ⟨16, by omega⟩ sDitRestored sGpr16
  -- Phase 8: epilogue restores SSBS=1, callee-saved x19..x30 + SP_EL0, preserves scrubbed state
  exitDit : sExit.regs.PSTATE.DIT = sGpr16.regs.PSTATE.DIT
  exitSsbs : sExit.regs.PSTATE.SSBS = 1#1
  exitCalleeGpr : ∀ i : Fin 31, 19 ≤ i.val → sExit.regs.gpr[i] = s0.regs.gpr[i]
  exitCalleeSp : sExit.regs.SP_EL0 = s0.regs.SP_EL0
  exitScratchKeep : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 →
    sExit.regs.gpr[i] = sGpr16.regs.gpr[i]
  exitNzcvKeep : sExit.regs.PSTATE.N = sGpr16.regs.PSTATE.N ∧
    sExit.regs.PSTATE.Z = sGpr16.regs.PSTATE.Z ∧
    sExit.regs.PSTATE.C = sGpr16.regs.PSTATE.C ∧
    sExit.regs.PSTATE.V = sGpr16.regs.PSTATE.V
  exitMemKeep : sExit.mem = sGpr16.mem

/-- Composing the 8 envelope phases automatically discharges `EnvelopePost` with
`scrubbed pa ↔ pa ∈ [stackBase, stackBase+4096) ∪ [slotBase, slotBase+8)` and NZCV `0110`. -/
theorem envelopePhases_to_envelopePost {stackBase slotBase : Nat} {s0 sExit : State}
    (ep : EnvelopePhases stackBase slotBase s0 sExit) :
    EnvelopePost
      (fun pa => (stackBase ≤ pa ∧ pa < stackBase + 4096) ∨
                 (slotBase ≤ pa ∧ pa < slotBase + 8))
      0#1 1#1 1#1 0#1 s0 sExit := by
  obtain ⟨h17z, _, _, _, h17mem⟩ := gprZeroMask_sound ep.gpr17Scrub
  have hditRest : ep.sDitRestored.regs.PSTATE.DIT = s0.regs.PSTATE.DIT :=
    CertiFFI.Card.Rules.Release.TwoRun.Dit.restore16 ep.ditSave ep.slotReload ep.ditRestore
  have hditExit : sExit.regs.PSTATE.DIT = s0.regs.PSTATE.DIT := by
    rw [ep.exitDit, ep.gpr16Scrub.keepPstate, hditRest]
  have hcal : Agree calleeSavedLocs s0.regs sExit.regs :=
    agree_calleeSavedLocs_of_eq (fun i hi => (ep.exitCalleeGpr i hi).symm) ep.exitCalleeSp.symm
  have hscr : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 → sExit.regs.gpr[i] = 0#64 := by
    intro i h1 h2
    rw [ep.exitScratchKeep i h1 h2]
    rcases mem_envelopeScratchOrder17_or_16 i h1 h2 with hi16 | hmem
    · rw [hi16]; exact ep.gpr16Scrub.zeroed
    · have hne : i ≠ ⟨16, by omega⟩ := by
        intro heq
        unfold envelopeScratchOrder17 at hmem
        rw [heq, List.mem_filter] at hmem
        exact (of_decide_eq_true hmem.2).2.2 rfl
      rw [ep.gpr16Scrub.otherGpr i hne, ep.ditRestoreKeepGpr,
        ep.slotKeepOtherGpr i hne, ep.nzcvScrub.keepGpr]
      exact h17z i hmem
  have hnzcv : sExit.regs.PSTATE.N = 0#1 ∧ sExit.regs.PSTATE.Z = 1#1 ∧
      sExit.regs.PSTATE.C = 1#1 ∧ sExit.regs.PSTATE.V = 0#1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ep.exitNzcvKeep.1, ep.gpr16Scrub.keepPstate, ep.ditRestoreKeepNzcv.1,
        ep.slotKeepNzcv.1, ep.nzcvScrub.nzcv.1]
    · rw [ep.exitNzcvKeep.2.1, ep.gpr16Scrub.keepPstate, ep.ditRestoreKeepNzcv.2.1,
        ep.slotKeepNzcv.2.1, ep.nzcvScrub.nzcv.2.1]
    · rw [ep.exitNzcvKeep.2.2.1, ep.gpr16Scrub.keepPstate, ep.ditRestoreKeepNzcv.2.2.1,
        ep.slotKeepNzcv.2.2.1, ep.nzcvScrub.nzcv.2.2.1]
    · rw [ep.exitNzcvKeep.2.2.2, ep.gpr16Scrub.keepPstate, ep.ditRestoreKeepNzcv.2.2.2,
        ep.slotKeepNzcv.2.2.2, ep.nzcvScrub.nzcv.2.2.2]
  have hmem : ∀ pa, (stackBase ≤ pa ∧ pa < stackBase + 4096) ∨
      (slotBase ≤ pa ∧ pa < slotBase + 8) → sExit.mem.get? pa = some 0#8 := by
    have hslot' : ZeroSlot8 slotBase ep.sStackScrub ep.sSlotScrub := by
      have hmEq : ep.sNzcv.mem = ep.sStackScrub.mem := ep.nzcvScrub.keepMem.trans h17mem
      exact ⟨ep.slotScrub.1,
        fun pa h => (ep.slotScrub.2 pa h).trans (congrArg (·.get? pa) hmEq)⟩
    have hcomb := (zeroPairLoop_4096_then_zeroSlot8 ep.stackScrub hslot').1
    intro pa hin
    have hmemEq : sExit.mem = ep.sSlotScrub.mem :=
      ep.exitMemKeep.trans (ep.gpr16Scrub.keepMem.trans ep.ditRestoreKeepMem)
    rw [hmemEq]
    exact hcomb pa hin
  exact ⟨hditExit, ep.exitSsbs, hcal, hscr, hnzcv, hmem⟩

/-- SP-relative specialization of `envelopePhases_to_envelopePost`: under `EnvelopeEntry s0`
(`4128 ≤ SP_EL0`), an 8-phase envelope at `stackBase = SP - 4128` and `slotBase = SP - 16`
discharges `EnvelopePost (envelopeScrubbed s0) 0#1 1#1 1#1 0#1 s0 sExit` directly (ready for
all four state-dependent `ct2_r4_{spec,g,v4,v5}_of_envelope` master lifts). -/
theorem envelopePhases_to_envelopePost_sp {s0 sExit : State}
    (hent : EnvelopeEntry s0)
    (ep : EnvelopePhases (s0.regs.SP_EL0.toNat - 4128) (s0.regs.SP_EL0.toNat - 16) s0 sExit) :
    EnvelopePost (envelopeScrubbed s0) 0#1 1#1 1#1 0#1 s0 sExit := by
  have hp := envelopePhases_to_envelopePost ep
  have hroom := hent.spRoom
  refine ⟨hp.ditRestored, hp.ssbsRestored, hp.calleeSaved, hp.scratchZero, hp.nzcvConst, ?_⟩
  intro pa hin
  apply hp.memZeroed pa
  unfold envelopeScrubbed at hin
  rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, by omega⟩
  · right; exact ⟨h1, by omega⟩

/-! ## 7. Concrete DIT envelope lifecycle + generic output `ResiduePolicy` -/

/-- DIT envelope round-trip connecting `Dit.save16`, `MSR DIT, #1` (`Dit.Op.setBit 1#1`),
a `DitPreserving` kernel body (`CT1Lift.dit_preserved_runG`), and `Dit.restore16`.
Proves both that `PSTATE.DIT = 1#1` holds at the end of the body AND that the caller's
`PSTATE.DIT` is restored on exit. -/
theorem dit_envelope_roundtrip {step : State → State → Prop} {inv : State → Prop}
    {s0 s1 s2 s3 s4 s5 : State} {n : Nat}
    (hsave : CertiFFI.Card.Rules.Release.TwoRun.Dit.Retired (.save 16) s0 s1)
    (hset : CertiFFI.Card.Rules.Release.TwoRun.Dit.Retired (.setBit 1#1) s1 s2)
    (hinv2 : inv s2)
    (hpres : DitPreserving step inv 1#1)
    (hbody : CertiFFI.Card.Rules.Std.Cycle.RunG step n s2 s3)
    (hload : s4.regs.gpr[16] = s1.regs.gpr[16])
    (hrest : CertiFFI.Card.Rules.Release.TwoRun.Dit.Retired (.restore 16) s4 s5) :
    s2.regs.PSTATE.DIT = 1#1 ∧
    s3.regs.PSTATE.DIT = 1#1 ∧
    s5.regs.PSTATE.DIT = s0.regs.PSTATE.DIT := by
  have hdit2 : s2.regs.PSTATE.DIT = 1#1 :=
    (CertiFFI.Card.Rules.Release.TwoRun.Dit.effect hset).1
  have hdit3 : s3.regs.PSTATE.DIT = 1#1 :=
    (dit_preserved_runG hpres hinv2 hdit2 hbody).2
  have hdit5 : s5.regs.PSTATE.DIT = s0.regs.PSTATE.DIT :=
    CertiFFI.Card.Rules.Release.TwoRun.Dit.restore16 hsave hload hrest
  exact ⟨hdit2, hdit3, hdit5⟩

/-- Generic single-output-buffer `ResiduePolicy`: public arguments `x0..x4`, zero unchanged
output regs, zero secret output regs (`x0` returns public status), and a single output buffer
`[outPa, outPa + outLen)`. -/
def outputResiduePolicy (outPa outLen : Nat) : ResiduePolicy where
  pubArgRegs :=
    [Loc.gpr ⟨0, by omega⟩, Loc.gpr ⟨1, by omega⟩, Loc.gpr ⟨2, by omega⟩,
     Loc.gpr ⟨3, by omega⟩, Loc.gpr ⟨4, by omega⟩]
  unchangedOutRegs := []
  declSecretOutRegs := []
  declSecretOutMem := fun pa => outPa ≤ pa ∧ pa < outPa + outLen

theorem outputResiduePolicy_wellFormed (outPa outLen : Nat) :
    ResiduePolicy.WellFormed (outputResiduePolicy outPa outLen) [⟨outPa, outLen⟩] := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro pa; simp [outputResiduePolicy, inMemRegions]

theorem outputResiduePolicy_wellFormedV2 (outPa outLen : Nat)
    (hbound : outLen ≤ maxDeclSecretMemBytes) :
    ResiduePolicy.WellFormedV2 (outputResiduePolicy outPa outLen) [⟨outPa, outLen⟩] := by
  refine ⟨outputResiduePolicy_wellFormed outPa outLen, ?_⟩
  simpa [totalMemRegionBytes] using hbound

theorem outputResiduePolicy_pubArgs_ok (outPa outLen : Nat) :
    ∀ l ∈ (outputResiduePolicy outPa outLen).pubArgRegs,
      l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs := by
  unfold outputResiduePolicy
  dsimp only
  decide +kernel

/-- Non-vacuity witness: `outputResiduePolicy` is `WellFormedV2` (within the 1 MiB MED-12 cap
for any `outLen ≤ maxDeclSecretMemBytes`, e.g., 65 bytes), all public argument registers are
covered by `x0 ∪ callerScratchLocs`, and every scrub phase (`GprZeroMask`, `SubsXzrStep`,
`ZeroPairLoop 256`, `ZeroSlot8`) is constructively inhabited for every state `s`. -/
theorem gprZeroStep_exists (k : Fin 31) (s : State) : ∃ t, GprZeroStep k s t := by
  refine ⟨{ s with regs := { s.regs with gpr := s.regs.gpr.set k.val 0#64 k.isLt } },
    ?_, ?_, rfl, rfl, rfl⟩
  · simp
  · intro j hne
    have hval : k.val ≠ j.val := fun h => hne (Fin.ext h.symm)
    simp [hval]

theorem gprZeroMask_exists : ∀ (ks : List (Fin 31)) (s : State), ∃ t, GprZeroMask ks s t
  | [], s => ⟨s, .nil s⟩
  | k :: ks, s => by
    obtain ⟨s₁, h1⟩ := gprZeroStep_exists k s
    obtain ⟨s₂, h2⟩ := gprZeroMask_exists ks s₁
    exact ⟨s₂, .cons h1 h2⟩

theorem subsXzrStep_exists (s : State) : ∃ t, SubsXzrStep s t :=
  ⟨{ s with regs := { s.regs with PSTATE :=
      { s.regs.PSTATE with N := 0#1, Z := 1#1, C := 1#1, V := 0#1 } } },
   ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

private def zeroMemRange :
    Nat → Nat → Std.ExtHashMap Nat (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | _, 0, m => m
  | base, len + 1, m => (zeroMemRange base len m).insert (base + len) 0#8

private theorem zeroMemRange_sound :
    ∀ (base len : Nat) (m : Std.ExtHashMap Nat (BitVec 8)),
      (∀ pa, base ≤ pa → pa < base + len → (zeroMemRange base len m).get? pa = some 0#8) ∧
      (∀ pa, ¬(base ≤ pa ∧ pa < base + len) →
        (zeroMemRange base len m).get? pa = m.get? pa)
  | base, 0, m => ⟨fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | base, len + 1, m => by
    obtain ⟨hz, hk⟩ := zeroMemRange_sound base len m
    constructor
    · intro pa hlo hhi
      unfold zeroMemRange
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      by_cases hlast : pa = base + len
      · subst hlast; simp
      · have hne : (base + len == pa) = false := beq_false_of_ne (fun h => hlast h.symm)
        rw [hne, ← Std.ExtHashMap.get?_eq_getElem?]
        exact hz pa hlo (by omega)
    · intro pa hout
      unfold zeroMemRange
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : (base + len == pa) = false :=
        beq_false_of_ne (fun h => hout ⟨by omega, by omega⟩)
      rw [hne, ← Std.ExtHashMap.get?_eq_getElem?]
      exact hk pa (fun h => hout ⟨h.1, by omega⟩)

theorem zeroPair16_exists (base : Nat) (s : State) : ∃ t, ZeroPair16 base s t :=
  ⟨{ s with mem := zeroMemRange base 16 s.mem }, zeroMemRange_sound base 16 s.mem⟩

theorem zeroPairLoop_exists : ∀ (k base : Nat) (s : State), ∃ t, ZeroPairLoop k base s t
  | 0, base, s => ⟨s, .zero base s⟩
  | k + 1, base, s => by
    obtain ⟨s₁, h1⟩ := zeroPair16_exists base s
    obtain ⟨s₂, h2⟩ := zeroPairLoop_exists k (base + 16) s₁
    exact ⟨s₂, .step h1 h2⟩

theorem zeroSlot8_exists (base : Nat) (s : State) : ∃ t, ZeroSlot8 base s t :=
  ⟨{ s with mem := zeroMemRange base 8 s.mem }, zeroMemRange_sound base 8 s.mem⟩

theorem ct2Envelope_nonvacuous :
    (∀ outPa : Nat,
      ResiduePolicy.WellFormedV2 (outputResiduePolicy outPa 65) [⟨outPa, 65⟩]) ∧
    (∀ outPa outLen : Nat, ∀ l ∈ (outputResiduePolicy outPa outLen).pubArgRegs,
      l = Loc.gpr ⟨0, by omega⟩ ∨ l ∈ callerScratchLocs) ∧
    (∀ (pub : List Loc) (pubMem : Nat → Prop) (s₁ s₂ : State),
      Loc.field .SP_EL0 ∈ pub → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      (∀ pa, envelopeScrubbed s₁ pa ↔ envelopeScrubbed s₂ pa) ∧
      (∀ pa, envelopeFrameSave s₁ pa ↔ envelopeFrameSave s₂ pa)) ∧
    (∀ s : State, EnvelopeEntry s →
      ∀ pa, ¬(envelopeScrubbed s pa ∧ envelopeFrameSave s pa)) ∧
    (∀ s : State, ∃ t, GprZeroMask envelopeScratchOrder17 s t) ∧
    (∀ s : State, ∃ t, SubsXzrStep s t) ∧
    (∀ base : Nat, ∀ s : State, ∃ t, ZeroPairLoop 256 base s t) ∧
    (∀ base : Nat, ∀ s : State, ∃ t, ZeroSlot8 base s t) :=
  ⟨fun outPa => outputResiduePolicy_wellFormedV2 outPa 65 (by decide),
   outputResiduePolicy_pubArgs_ok,
   fun _ _ _ _ hsp hlow => ⟨envelopeScrubbed_lowEq hsp hlow, envelopeFrameSave_lowEq hsp hlow⟩,
   fun _ hent => envelopeScrubbed_disjoint_frameSave hent.spRoom,
   gprZeroMask_exists envelopeScratchOrder17,
   subsXzrStep_exists,
   zeroPairLoop_exists 256,
   zeroSlot8_exists⟩

end CertiFFI.Card.Walk.CT2Envelope
end
