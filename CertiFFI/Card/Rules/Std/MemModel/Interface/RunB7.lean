/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run

/-!
# Thin Foundational Interface for Option B Stage 2 (B7: vvar Seqlock & Flag-Only Env Writes)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629; Rule 7).

Two refinements of Stage 1 (`Interface/Run.lean`) from hardware measurements (`GB10-C2-LEDGER` §5):
1. **D1738(a) vvar seqlock carve-out**: the pinned vDSO reads `[vvar]` time data with `LDP` inside
   seqlock read sections, so an environment write can land between an `LDP`'s two single-copy
   accesses and `BlocksAtBoundaries` is FALSE for cycles inside those sections.
   * `boundaryOrderOutside inSec R` drops ALL boundary order for cycle steps in `inSec`, while
     keeping full boundary ordering for every cycle outside `inSec` and between atomic steps.
     Because `boundaryOrderOutside` alone would allow a seqlock read to observe an env write many
     steps later, correctness for cycles inside `inSec` rests ENTIRELY on `SeqlockPassEquiv`.
   * `SeqlockReadOnly inSec R` states that carved-out seqlock cycles perform no explicit writes
     (true for vDSO `ldr`/`dmb ishld`/`ldp` sections), ensuring `obs_chain` holds verbatim for
     every cycle outside `inSec`.
   * `VdsoAnchor` anchors `inSec` to a pinned vDSO `buildId`, mapping base, and section offset
     ranges.
   * `SeqlockPassEquiv` states the named pass-level premise for intervals `[lo, hi)` of carved-out
     cycles: post-pass state modulo dead scratch registers equals a race-free sequential pass
     using ONLY the env writes inside `[lo, hi)`.
2. **Hardware AF (`TCR_EL1.HA`) flag-only env descriptor writes**: when hardware AF is enabled and
   the OS ages AF on resident pages mid-run, env-side flag-only updates to little-endian 8-byte
   descriptors (`SCTLR_EL1.EE = 0`, maintained by `SysOK`/`KernelMaintained`) are the normal case.
   * `FlagsOnlyByte off b1 b2` characterizes byte-level agreement modulo AP[2]/DBM (bit 7 = byte 0
     bit 7) and AF (bit 10 = byte 1 bit 2), matching `IsaWitness.Std.Translate.FlagsOnly`.
   * `EnvDescFlagsOnly endMem inWindow descAddrs R` is scoped to a step window `inWindow` (e.g.,
     post-seal / card window after `mlockall` + R1 knobs exclude `kcompactd`/`khugepaged`/swap-out/
     NUMA-hinting `PROT_NONE`, so `.env` descriptor writes in `inWindow` are flag-only; pre-seal
     or kernel-initiated page-table mutations are outside `inWindow` or classified `.os`).

## Ledger Instantiation Guard (reviewer-2 MED-2)
The parameters `inSec`, `inWindow`, `descAddrs`, `ScratchMod`, `actualAfter`, `seqAfter` are free
at the interface level and MUST be pinned by the deployment/ledger (leaving `ScratchMod := ⊤` or
`descAddrs := ∅` would be vacuous):
* `inSec R k` pinned to `VdsoAnchor.inSection a (cyclePC R k)` for the pinned vDSO anchor `a`
  (a broader `inSec` weakens `ConformsRunV2BOutside` and strengthens `SeqlockPassEquiv`);
* `descAddrs` pinned to the PAs of every descriptor read by the thread's walks;
* `ScratchMod` pinned to equality on all architectural state outside dead loop-scratch registers;
* `actualAfter` / `seqAfter` pinned to the real run's post-pass state vs Sail's sequential pass
  applying ONLY the env writes inside `[lo, hi)`.
-/

open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-! ## 1. D1738(a) vvar seqlock carve-out -/

/-- Does `e` belong to a user cycle step inside the carved-out seqlock section `inSec`?
Initial writes and atomic OS/environment steps are never inside a user seqlock read section. -/
def RunEv.inSeqlockCycle (inSec : Nat → Prop) {R : HwRunTrace} : RunEv R → Prop
  | .init _ => False
  | .step i _ =>
      inSec i.val ∧
        match R.steps[i] with
        | .cycle _ => True
        | .atomic _ _ => False

/-- Step-boundary order outside carved-out seqlock read sections (D1738(a), B7):
identical to `boundaryOrder R`, except neither endpoint is a user cycle in `inSec`.
Because ALL boundary order is dropped for `inSec` cycles, this premise alone permits a seqlock
read to observe an env write many steps later; correctness for `inSec` cycles rests entirely on
`SeqlockPassEquiv`. All boundary constraints remain in force for cycles outside `inSec` and
between atomic steps. -/
def boundaryOrderOutside (inSec : Nat → Prop) (R : HwRunTrace) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      i1.val < i2.val ∧
        (RunEv.isAtomic (.step i1 e1) = true ∨ RunEv.isAtomic (.step i2 e2) = true) ∧
        ¬ RunEv.inSeqlockCycle inSec (.step i1 e1) ∧
        ¬ RunEv.inSeqlockCycle inSec (.step i2 e2)
  | _, _ => False

/-- Ordering-only boundary premise outside carved-out seqlock read sections (B7):
`Cat.ob v ex` is acyclic together with `boundaryOrderOutside inSec R`. -/
def BlocksAtBoundariesOutside (inSec : Nat → Prop) (v : Variant) (R : HwRunTrace)
    (ex : CandidateExec (RunEv R)) : Prop :=
  Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrderOutside inSec R)))

/-- Every user cycle step inside `inSec` performs no explicit memory writes (true for the vDSO
seqlock read sections, which execute only `ldr`/`dmb ishld`/`ldp`). Guarantees that all writes
in `R` lie in atomic steps or cycles outside `inSec`, so `obs_chain` composes cleanly outside
`inSec`. -/
def SeqlockReadOnly (inSec : Nat → Prop) (R : HwRunTrace) : Prop :=
  ∀ (i : Fin R.steps.length) (tr : HwTrace),
    inSec i.val → R.steps[i] = .cycle tr →
      ∀ e : tr.carrier, (tr.base.ev e).tid.isSome = true → (tr.base.ev e).isW = false

/-- Multi-agent run-level C2 conformance with carved-out boundary ordering (Option B + D1738(a),
named premise): every executed run `R` has a `Cat.Consistent` multi-agent realizing execution `ex`
satisfying `BlocksAtBoundariesOutside (inSec R)`. The ledger pins `inSec R k` to
`VdsoAnchor.inSection a (cyclePC R k)`. -/
def ConformsRunV2BOutside (C : ChipMemConfig) (inSec : HwRunTrace → Nat → Prop)
    (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∃ ex : CandidateExec (RunEv R),
      RealizesRunV2 C.variant R ex ∧ Cat.Consistent C.variant ex ∧
        BlocksAtBoundariesOutside (inSec R) C.variant R ex

/-- Anchor for the carved-out vDSO seqlock read sections: pinned vDSO ELF build-id, runtime
mapping base, and inclusive byte-offset ranges of every seqlock read section in that binary. -/
structure VdsoAnchor where
  buildId : String
  vdsoBase : Nat
  seqlockRanges : List (Nat × Nat)

/-- Whether a program counter `pc` falls inside one of the anchored vDSO seqlock read sections. -/
def VdsoAnchor.inSection (a : VdsoAnchor) (pc : Nat) : Prop :=
  ∃ r ∈ a.seqlockRanges, a.vdsoBase + r.1 ≤ pc ∧ pc ≤ a.vdsoBase + r.2

/-- Named pass-level premise for D1738(a) (abstract over the architectural state `σ`):
for every contiguous seqlock pass `[lo, hi)` (where every cycle in `[lo, hi)` is in `inSec`),
the post-pass state agrees (modulo `ScratchMod`, pinned by the ledger to equality outside dead
loop-scratch registers) with a race-free sequential execution `seqAfter R lo hi` of the pass
starting from the pre-pass memory and applying ONLY the atomic environment writes inside
`[lo, hi)`. -/
def SeqlockPassEquiv {σ : Type} (ScratchMod : σ → σ → Prop)
    (inSec : HwRunTrace → Nat → Prop)
    (actualAfter seqAfter : HwRunTrace → Nat → Nat → σ)
    (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∀ lo hi : Nat, lo < hi → hi ≤ R.steps.length →
      (∀ k : Fin R.steps.length, lo ≤ k.val → k.val < hi →
        (∃ tr, R.steps[k] = .cycle tr) → inSec R k.val) →
      ScratchMod (actualAfter R lo hi) (seqAfter R lo hi)

/-! ## 2. Hardware AF (`TCR_EL1.HA`) flag-only env descriptor writes -/

/-- Two bytes at byte-offset `off` within an 8-byte little-endian AArch64 translation-table
descriptor (`SCTLR_EL1.EE = 0`, maintained by `SysOK`/`KernelMaintained`) agree on every bit
except AP[2]/DBM (bit 7 = byte 0 bit 7) and AF (bit 10 = byte 1 bit 2). Byte-level counterpart of
`IsaWitness.Std.Translate.FlagsOnly`. -/
def FlagsOnlyByte (off : Nat) (b1 b2 : BitVec 8) : Prop :=
  match off % 8 with
  | 0 => ∀ k : Nat, k ≠ 7 → b2.toNat.testBit k = b1.toNat.testBit k
  | 1 => ∀ k : Nat, k ≠ 2 → b2.toNat.testBit k = b1.toNat.testBit k
  | _ => b2 = b1

/-- Window-scoped flag-only env descriptor write premise: for every step `i` in `inWindow`
(pinned by the ledger to the post-seal / card window, after `mlockall` and R1 knobs exclude
`kcompactd`/`khugepaged`/swap-out/NUMA-hinting `PROT_NONE`), every atomic `.env` write in `R` to
a walked descriptor address (`descAddrs p.1`, pinned to all descriptors read by the thread's
walks) changes at most the AF (bit 10) / AP[2]-DBM (bit 7) bits relative to the pre-step memory
`memAt endMem R i`. Pre-seal or kernel-initiated page-table mutations are outside `inWindow` or
classified `.os`. -/
def EnvDescFlagsOnly (endMem : HwTrace → Addr → BitVec 8) (inWindow : Nat → Prop)
    (descAddrs : Addr → Prop) (R : HwRunTrace) : Prop :=
  ∀ (i : Nat) (ws : List (Addr × BitVec 8)),
    inWindow i → R.steps[i]? = some (.atomic .env ws) →
      ∀ p ∈ ws, descAddrs p.1 →
        FlagsOnlyByte (p.1.toNat % 8) (memAt endMem R i p.1) p.2

end
end CertiFFI.Card.Rules.Std.MemModel.Conformance
