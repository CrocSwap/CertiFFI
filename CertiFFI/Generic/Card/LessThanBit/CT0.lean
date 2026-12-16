/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.TwoRunCycle
public import IsaWitness.ModelIface.Arch.Export.QuietPoll

/-!
# `Generic.Card.LessThanBit.CT0`: CT0's statement for the card (O1, tworun; FOR REVIEW, rev 2)

**Claim** (`CT0LessThanBit base pa pb sec`, cited for every `sec` with `LimbPAs` and
`FetchReady (¬ sec)`): run the card's 35 words from `base` twice, from two
states that agree on everything public, where public is everything except the bytes of the two
secret 32-byte limb objects (`[pa + 8, pa + 40)`, `[pb + 8, pb + 40)`, whose physical pages are
in `sec`) and the card's scratch registers `x8 … x14`. Then the 35-step runs, from entry to the
return (the 35th step is `RET`), produce the same observations (`SameObs eraseValue`: the same
events, with values erased, so the same PCs, memory addresses and access kinds), both return to
the caller's `x30`, and end in states that agree on everything public except the result
register `x0` (secret after word 33). Uninterrupted window only: a run with a kernel entry inside
the window is not a `RunG 35` run of `UserCycle`, so CT0 says nothing about it.

* The **program**: `words` at `base`, bound in the scope by `CodeImage base` (the 140 code bytes in
  the EL0 fetch and read views, as `XView`/`CardEntryU.code`); `FetchReady (¬ sec)` makes them
  public. The **secret**: the limb bytes (memory outside `pubMem`) and the scratch registers.
* **Labels** (`ltbLab sec k`, one per step `k`): public registers `ltbPub k` = the cycle's public
  set `cyclePubE` without `x8 … x14` (and without `x0` from step 34 on); public memory = every PA
  outside `sec`. `x0`, `x1` (the limb pointers, LDP bases at words 0, 1, 12, 15) and `x30` (the
  return address) are public.
* **Scope** (`LtbScope base pa pb sec k`, in each label's `sinv`): at word `k`'s PC; the code
  image; `x0 = pa`, `x1 = pb` at entry; the limb bytes readable in the EL0 read view (the view
  `CardEntryS`/`XView` use) over Normal leaves, with their PAs in `sec`;
  `Debug.Off` (no self-hosted debug, PMU and SPE
  quiet), `Debug.UserCtx` (EL0 AArch64), no FEAT_NMI, no interrupt pending (`QuietPend`,
  `CC-TR-IRQPUBLIC`), FEAT_TME off, `BttNotReset`, `EdesrZero`, `FetchReady` on the public memory
  (`CC-TR-CODEPUB`), `ProfInv` (BTYPE 0, no GCS).
* **Claim conditions**: `CC-TR-UNKNOWN` (`Low.choice` in `SLow`), `CC-TR-IRQPUBLIC` (`QuietPend`),
  `CC-TR-CODEPUB` (`FetchReady`), and `CC-TR-SYSREGEQ` as the explicit premise `LtbSysRegEq`
  (related states at every label have equal registers outside EL0 user content) until launch-1's
  walk congruence (O11) replaces it; then the premise is deleted and nothing else changes.
* **Not covered**: timing, including operand-dependent latency; `PSTATE.DIT = 0` at entry (Doug
  D1983: DIT = 1 is the basis of the timing levels CT1/CT2); runs with a kernel entry inside the
  window (the env-step lift, open); SIMD low halves `d8 … d15` across a resume; pre-seal calls
  (the card instance quantifies over post-seal TrustV runs); runs at different memory layouts
  (ASLR: public memory and public control registers make both runs share one layout); any
  observer beyond the architectural one (the observations are the model's events: PCs, addresses,
  access kinds; no caches, predictors or other microarchitectural state).

PENDING the M3 store: the public base becomes `cyclePubP` (`cyclePubE` plus the profiling reads)
and the scope gains `BrbeOffR` (from `CardEntryS` chip facts). Not proved here: statement only.
-/

@[expose] public section
set_option autoImplicit false

open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
namespace CertiFFI.Generic.Card.LessThanBit

/-- The scratch registers carrying limb-derived values before step `k`: `x8 … x14` always (the
caller's values there are not assumed equal), and `x0` from step 34 on (`lsr x0, x8, #63`). -/
def secretGpr (k i : Nat) : Bool := (8 ≤ i && i ≤ 14) || (34 ≤ k && i = 0)

/-- Public registers before step `k`. -/
noncomputable def ltbPub (k : Nat) : List Loc :=
  cyclePubE.filter fun l => match l with
    | .gpr i => !secretGpr k i.val
    | _ => true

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
def LtbScope (base pa pb : BitVec 64) (sec : Nat → Prop) (k : Nat) (s : State) : Prop :=
  s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ CodeImage base s ∧
  (k = 0 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb) ∧
  LimbPAs pa sec s ∧ LimbPAs pb sec s ∧
  Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
  IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
  featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs ∧
  FetchReady (fun p => ¬ sec p) s ∧ IsaWitness.Forms.TwoRun.ProfInv s.regs

/-- The label before step `k`. -/
noncomputable def ltbLab (base pa pb : BitVec 64) (sec : Nat → Prop) (k : Nat) : SLab where
  lab := { pub := ltbPub k, pubMem := fun p => ¬ sec p, inv := fun _ => True }
  sinv := LtbScope base pa pb sec k

/-- `CC-TR-SYSREGEQ` for the card's labels, explicit until O11: states related at any label have
equal registers outside EL0 user content. -/
noncomputable def LtbSysRegEq (base pa pb : BitVec 64) (sec : Nat → Prop) : Prop :=
  ∀ k, k ≤ 35 → ∀ u u', SLow (ltbLab base pa pb sec k) u u' →
    IsaWitness.Std.Leak.UserContentRegsEq u.regs u'.regs

/-- **CT0 for the card** (statement): two runs from states public-equal at entry produce the
same observations over the card's 35 steps, entry to return, both return to the caller's `x30`,
and end public-equal. -/
noncomputable def CT0LessThanBit (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (base pa pb : BitVec 64) (sec : Nat → Prop) : Prop :=
  LtbSysRegEq base pa pb sec →
  ∀ s s' t, SLow (ltbLab base pa pb sec 0) s s' → RunG (UserCycle real inv) 35 s t →
    ∃ t', RunG (UserCycle real inv) 35 s' t' ∧
      SameObs IsaWitness.Std.Leak.eraseValue s t s' t' ∧
      t.regs._PC = s.regs.gpr[30] ∧ t'.regs._PC = t.regs._PC ∧
      Low (ltbLab base pa pb sec 35).lab t t'

end CertiFFI.Generic.Card.LessThanBit
