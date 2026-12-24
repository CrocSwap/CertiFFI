/- SPDX-License-Identifier: Apache-2.0 -/
/- DRAFT DEFINITIONS. DO NOT BUILD A CLAIM ON THEM.
   Some of these definitions differ from the text of our security-grades standard (v2),
   others share a gap with that text. We found this by reading, not by a proof in Lean.
   Some can hold for code that does not have the property.
   No claim that README.md or docs/MATRIX.md names uses this file. Other modules here do.
   "Canonical", "closed" and "valid release claim" below refer to earlier reviews, not to a finished definition.
   Known gaps in this file, perhaps not all: CT_S0 is a pattern check and does not include CT0; the branch-history item accepts only CLRBHB, a no-op on a chip without FEAT_CLRBHB; SSBS = 0 is asked of the states in `inv`, not of every state the run reaches; CT_S1 has no fixed speculation model. -/
module
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.CT1
public import CertiFFI.Grades.Interface.Config

/-!
# CT-S0 (Structural Decided Profile) & CT-S1 (Speculative CT0 Interface) (D1640, [F])

- `CT_S0`: structural decided checks per variant (`v1_bcb`, `v2_bhb`, `v4_ssb`,
  `sls`) over the reviewed `CodeImage` bytes of the reachable code closure
  (NOT a speculative semantics).
- `CT_S1`: speculative CT0 over a bounded mispredict window (`SpecModel`, OPEN).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- Speculative variant tags for the CT-S0 structural profile. -/
inductive SpecVariant where
  | v1_bcb
  | v2_bhb
  | v4_ssb
  | sls

/-- Pinned reachable code closure as `(address, 32-bit instruction word)` pairs. -/
abbrev CodeImage := List (BitVec 64 × BitVec 32)

/-- Deterministic structural check per variant over `CodeImage`, optionally
    backed by a hardware mitigation flag in `GradeConfig`. -/
structure SpecVariantCheck where
  variant : SpecVariant
  decidedOk : CodeImage → Bool
  hwBacked : GradeConfig → Bool

/-- **CT-S0 (Speculation-Hardened Structural Profile — Decided Check)**. -/
def CT_S0 (cfg : GradeConfig) (img : CodeImage) (checks : List SpecVariantCheck) : Prop :=
  ∀ c ∈ checks, c.decidedOk img = true ∨ c.hwBacked cfg = true

/-- **CT-S1** speculative semantics interface over a bounded mispredict window (OPEN). -/
structure SpecModel (Obs : Type) where
  window : Nat
  specRun : State → Obs → Prop

/-- **CT-S1 (Speculative CT0 over a Bounded Mispredict Window)**. -/
def CT_S1 {Obs : Type} (M : SpecModel Obs) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop :=
  ∀ s₁ s₂ o₁ o₂, inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    M.specRun s₁ o₁ → M.specRun s₂ o₂ → o₁ = o₂


/-! ## HIGH-D / MED-3 / MED-4 Fix Addition: Pinned `CT_S0_Spec`

* `CT_S0` above is DEPRECATED (free `checks` list and arbitrary functions).
* `CT_S0_Spec` below requires `GradeConfig.Admissible cfg` (MED-3) and covers
  ALL 4 `SpecVariant`s via pinned `pinnedSpecCheck` and `hwSpecBacked` defs
  (HIGH-D, refuting PlantGr3 P7 `checks := []`).
* **MED-4 (research/on-demand interface)**: `CT_S1` / `SpecModel` above is a
  research / on-demand interface only (arbitrary `SpecModel.specRun` is
  unconstrained) and CANNOT appear in a release security-grade claim.
-/

/-- Pinned SLS check: every `RET` (`0xd65f03c0`) must be immediately followed
    by `SB` (`0xd50330ff`). -/
def checkSlsPinned : CodeImage → Bool
  | [] => true
  | [(_, w)] => w != 0xd65f03c0#32
  | (_, w₁) :: rest@((_, w₂) :: _) =>
    (w₁ != 0xd65f03c0#32 || w₂ == 0xd50330ff#32) && checkSlsPinned rest

/-- Pinned Spectre-v1 check: every conditional branch (`B.cond` `0x54000000`
    mask `0xff000010`) must be immediately followed by `CSDB` (`0xd503229f`) or
    `SB` (`0xd50330ff`). -/
def checkSpectreV1Pinned : CodeImage → Bool
  | [] => true
  | [(_, w)] => (w &&& 0xff000010#32) != 0x54000000#32
  | (_, w₁) :: rest@((_, w₂) :: _) =>
    ((w₁ &&& 0xff000010#32) != 0x54000000#32 ||
     w₂ == 0xd503229f#32 || w₂ == 0xd50330ff#32) && checkSpectreV1Pinned rest

/-- Pinned deterministic software checker across all four `SpecVariant`s. -/
def pinnedSpecCheck : SpecVariant → CodeImage → Bool
  | .v1_bcb, img => checkSpectreV1Pinned img
  | .v2_bhb, _ => false
  | .v4_ssb, _ => false
  | .sls, img => checkSlsPinned img

/-- Pinned hardware-mitigation backing predicate from L2 `GradeConfig`. -/
def hwSpecBacked : SpecVariant → GradeConfig → Bool
  | .v1_bcb, _ => false
  | .v2_bhb, cfg => cfg.csv2
  | .v4_ssb, cfg => cfg.ssbs
  | .sls, _ => false

/-- **Canonical CT-S0 (Speculative Hardening, HIGH-D + MED-3 closed)**:
    `cfg` is L1-admissible AND every `SpecVariant` (Spectre-v1, Spectre-v2,
    SSB, SLS) is discharged by its pinned software check or pinned hardware
    mitigation. -/
def CT_S0_Spec (cfg : GradeConfig) (img : CodeImage) : Prop :=
  GradeConfig.Admissible cfg ∧
  ∀ v : SpecVariant, pinnedSpecCheck v img = true ∨ hwSpecBacked v cfg = true


/-! ## HIGH-I / HIGH-J / MED-8 Addition: Address-Indexed `CT_S0_G`

Closes PlantGr4 P14 (`gb10_ctS0_badImg`):
* Looks up instructions by **address `a + 4#64`** (and decoded branch target),
  never by list adjacency.
* **SLS**: checks ALL four indirect/return transfers (`RET`, `BR`, `BLR`,
  `ERET`) for `SB` (`0xd50330ff#32`) at `a + 4#64`.
* **Spectre-v1 (`v1_bcb`)**: checks ALL conditional branches (`B.cond`,
  `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) for `SB` (`0xd50330ff#32`) at BOTH fallthrough
  `a + 4#64` AND the decoded branch target.
* **Spectre-v2 (`v2_bhb`)**: requires `cfg.csv2 = true` AND explicit
  `bhbMitigated : Prop` claim condition (MED-8: `cfg.csv2` alone is NOT enough).
* **SSB (`v4_ssb`)**: requires `cfg.ssbs = true` AND concrete runtime
  `∀ s, inv s → s.regs.PSTATE.SSBS = 0#1` (HIGH-J: `cfg.ssbs` alone is NOT
  enough).
-/

/-- A64 branch register encoding, with Rn cleared. The opc field selects BR, BLR or RET. -/
def branchRegisterBase (opc : BitVec 4) : BitVec 32 :=
  BitVec.append (BitVec.append (BitVec.append 0b1101011#7 opc) 31#5) 0#16

/-- Ignore the five Rn bits at 9:5. -/
def branchRegisterMask : BitVec 32 := ~~~(31#32 <<< 5)

/-- Unconditional branch with a zero immediate. -/
def branchImmediateBase : BitVec 32 := BitVec.append 0b000101#6 0#26

/-- SLS-relevant control transfers: `RET`, `BR`, `BLR`, `ERET`. -/
def isSlsTransfer (w : BitVec 32) : Bool :=
  ((w &&& branchRegisterMask) == (branchRegisterBase 2#4)) ||
  ((w &&& branchRegisterMask) == (branchRegisterBase 0#4)) ||
  ((w &&& branchRegisterMask) == (branchRegisterBase 1#4)) ||
  (w == 0xd69f03e0#32)

/-- Address-indexed SLS check: every `RET`/`BR`/`BLR`/`ERET` at address `a`
    has `SB` (`0xd50330ff#32`) at address `a + 4#64`. -/
def checkSlsAtAddr (img : CodeImage) : Bool :=
  img.all fun (a, w) =>
    !isSlsTransfer w || lookupWord img (a + 4#64) == some 0xd50330ff#32

/-- Decode signed branch target for `B.cond`, `CBZ`/`CBNZ`, or `TBZ`/`TBNZ`. -/
def condBranchTarget (a : BitVec 64) (w : BitVec 32) : Option (BitVec 64) :=
  if (w &&& 0xff000010#32) == 0x54000000#32 || (w &&& 0x7e000000#32) == 0x34000000#32 then
    -- imm19 at bits [23:5], sign-extended * 4
    let imm19 : BitVec 19 := BitVec.extractLsb 23 5 w
    some (a + (imm19.signExtend 64 <<< 2))
  else if (w &&& 0x7e000000#32) == 0x36000000#32 then
    -- imm14 at bits [18:5], sign-extended * 4
    let imm14 : BitVec 14 := BitVec.extractLsb 18 5 w
    some (a + (imm14.signExtend 64 <<< 2))
  else none

/-- Address-indexed Spectre-v1 check: every `B.cond`/`CBZ`/`CBNZ`/`TBZ`/`TBNZ`
    at address `a` has `SB` (`0xd50330ff#32`) at BOTH fallthrough `a + 4#64`
    and its decoded branch target. -/
def checkSpectreV1AtAddr (img : CodeImage) : Bool :=
  img.all fun (a, w) =>
    match condBranchTarget a w with
    | none => true
    | some tgt =>
      lookupWord img (a + 4#64) == some 0xd50330ff#32 &&
      lookupWord img tgt == some 0xd50330ff#32

/-- Entry BHB-barrier check: `entryPC` begins with `SB` (`0xd50330ff#32`) or
    `CLRBHB` (`0xd50322df#32`), eliminating free `bhbMitigated : Prop`. -/
def checkBhbEntry (img : CodeImage) (entryPC : BitVec 64) : Bool :=
  lookupWord img entryPC == some 0xd50330ff#32 ||
  lookupWord img entryPC == some 0xd50322df#32

/-- **Canonical CT-S0 (HIGH-I + HIGH-J + MED-3 + MED-8 + self-attack closed)**:
    Zero free `Prop` parameters; rules out `img := []` and `inv := False`:
    1. `GradeConfig.Admissible cfg`, `img ≠ []`, and `∃ s, inv s`.
    2. `checkSlsAtAddr img = true` (`RET`/`BR`/`BLR`/`ERET` all guarded at `a+4`).
    3. `checkSpectreV1AtAddr img = true` (`B.cond`/`CBZ`/`CBNZ`/`TBZ`/`TBNZ`
       guarded at both fallthrough `a+4` and target).
    4. `cfg.csv2 = true ∧ checkBhbEntry img entryPC = true`.
    5. `cfg.ssbs = true ∧ ∀ s, inv s → s.regs.PSTATE.SSBS = 0#1` (runtime SSBS=0). -/
def CT_S0_G (cfg : GradeConfig) (img : CodeImage) (entryPC : BitVec 64)
    (inv : State → Prop) : Prop :=
  GradeConfig.Admissible cfg ∧
  img ≠ [] ∧
  (∃ s : State, inv s) ∧
  checkSlsAtAddr img = true ∧
  checkSpectreV1AtAddr img = true ∧
  (cfg.csv2 = true ∧ checkBhbEntry img entryPC = true) ∧
  (cfg.ssbs = true ∧ ∀ s : State, inv s → s.regs.PSTATE.SSBS = 0#1)


/-! ## HIGH-K / MED-10 / MED-11 Addition: Reachable-Closure `CT_S0_V2`

* **HIGH-K (Plant P16 closed)**: binds `img` to `step` via `ImageBound` AND
  requires `CodeClosed img entryPC` (every direct/conditional branch target in
  `img` is in `img`'s domain, plus `entryPC` is in `img`).
* **MED-10 (Plant P17 closed)**: `isSlsTransferV2` covers all PAuth indirect/
  return forms (`RETAA`/`RETAB`, `BRAA*`/`BRAB*`, `BLRAA*`/`BLRAB*`,
  `ERETAA`/`ERETAB`), and `condBranchTargetV2` covers `BC.cond` (`FEAT_HBC`).
* **MED-11**: `checkBhbEntryV2` requires `CLRBHB` (`0xd50322df#32`), NOT `SB`.
-/

/-- **MED-10**: SLS-relevant control transfers including PAuth forms
    (`RET`/`RETAA`/`RETAB`, `BR`/`BRAA*`/`BRAB*`, `BLR`/`BLRAA*`/`BLRAB*`,
    `ERET`/`ERETAA`/`ERETAB`). -/
def isSlsTransferV2 (w : BitVec 32) : Bool :=
  ((w &&& 0xfffff000#32) == (branchRegisterBase 2#4)) ||
  ((w &&& 0xfffff000#32) == (branchRegisterBase 0#4)) ||
  ((w &&& 0xfefffc00#32) == 0xd71f0800#32) ||
  ((w &&& 0xfffff000#32) == (branchRegisterBase 1#4)) ||
  ((w &&& 0xfefffc00#32) == 0xd73f0800#32) ||
  (w == 0xd69f03e0#32) || (w == 0xd69f0bff#32) || (w == 0xd69f0fff#32)

/-- Address-indexed SLS check covering all PAuth and non-PAuth forms. -/
def checkSlsAtAddrV2 (img : CodeImage) : Bool :=
  img.all fun (a, w) =>
    !isSlsTransferV2 w || lookupWord img (a + 4#64) == some 0xd50330ff#32

/-- **MED-10**: conditional branch target decoder covering `B.cond`, `BC.cond`
    (`FEAT_HBC`), `CBZ`/`CBNZ`, and `TBZ`/`TBNZ`. -/
def condBranchTargetV2 (a : BitVec 64) (w : BitVec 32) : Option (BitVec 64) :=
  if (w &&& 0xff000000#32) == 0x54000000#32 || (w &&& 0x7e000000#32) == 0x34000000#32 then
    let imm19 : BitVec 19 := BitVec.extractLsb 23 5 w
    some (a + (imm19.signExtend 64 <<< 2))
  else if (w &&& 0x7e000000#32) == 0x36000000#32 then
    let imm14 : BitVec 14 := BitVec.extractLsb 18 5 w
    some (a + (imm14.signExtend 64 <<< 2))
  else none

/-- Direct unconditional branch (`B`/`BL`) target decoder for code closure. -/
def directBranchTarget (a : BitVec 64) (w : BitVec 32) : Option (BitVec 64) :=
  if (w &&& 0x7c000000#32) == branchImmediateBase then
    let imm26 : BitVec 26 := BitVec.extractLsb 25 0 w
    some (a + (imm26.signExtend 64 <<< 2))
  else none

/-- Address-indexed Spectre-v1 check covering `B.cond`, `BC.cond`, `CBZ`/`CBNZ`,
    `TBZ`/`TBNZ` at both fallthrough `a + 4#64` and decoded branch target. -/
def checkSpectreV1AtAddrV2 (img : CodeImage) : Bool :=
  img.all fun (a, w) =>
    match condBranchTargetV2 a w with
    | none => true
    | some tgt =>
      lookupWord img (a + 4#64) == some 0xd50330ff#32 &&
      lookupWord img tgt == some 0xd50330ff#32

/-- **HIGH-K**: code closure — `entryPC` is in `img`, and every conditional or
    direct branch target in `img` resolves to an instruction in `img`. -/
def checkCodeClosed (img : CodeImage) (entryPC : BitVec 64) : Bool :=
  (lookupWord img entryPC).isSome &&
  img.all fun (a, w) =>
    (match condBranchTargetV2 a w with
     | none => true
     | some tgt => (lookupWord img tgt).isSome) &&
    (match directBranchTarget a w with
     | none => true
     | some tgt => (lookupWord img tgt).isSome)

/-- **MED-11**: BHB entry check requires `CLRBHB` (`0xd50322df#32`) at `entryPC`
    (`SB` does not clear branch history). -/
def checkBhbEntryV2 (img : CodeImage) (entryPC : BitVec 64) : Bool :=
  lookupWord img entryPC == some 0xd50322df#32

/-- **Canonical CT-S0 V2 (HIGH-K + MED-10 + MED-11 closed)**:
    Ties `img` to `step`/`retPC` via `ImageBound` and `checkCodeClosed`,
    covers PAuth SLS + `BC.cond`, requires `CLRBHB`, and requires runtime
    `PSTATE.SSBS = 0#1`. -/
def CT_S0_V2 (cfg : GradeConfig) (img : CodeImage) (step : StepRel)
    (pubMem : Nat → Prop) (inv : State → Prop) (entryPC retPC : BitVec 64) : Prop :=
  GradeConfig.Admissible cfg ∧
  img ≠ [] ∧
  (∃ s : State, inv s ∧ s.regs._PC = entryPC) ∧
  ImageBound img pubMem inv step retPC ∧
  checkCodeClosed img entryPC = true ∧
  checkSlsAtAddrV2 img = true ∧
  checkSpectreV1AtAddrV2 img = true ∧
  (cfg.csv2 = true ∧ checkBhbEntryV2 img entryPC = true) ∧
  (cfg.ssbs = true ∧ ∀ s : State, inv s → s.regs.PSTATE.SSBS = 0#1)


/-! ## HIGH-N / LOW-9 (V3) Addition: Fallthrough-Closed `checkCodeClosedV3`
    & Canonical `CT_S0_V3` (ABI `ReturnFrom`, NO `retPC`) -/

/-- Unconditional control transfers that do NOT fall through to `a + 4#64`:
    `RET*`, `BR*`, `ERET*`, and unconditional `B` (`0x14000000` mask `0xfc000000`). -/
def isNoFallthrough (w : BitVec 32) : Bool :=
  ((w &&& 0xfffff000#32) == (branchRegisterBase 2#4)) ||
  ((w &&& 0xfffff000#32) == (branchRegisterBase 0#4)) ||
  ((w &&& 0xfefffc00#32) == 0xd71f0800#32) ||
  (w == 0xd69f03e0#32) || (w == 0xd69f0bff#32) || (w == 0xd69f0fff#32) ||
  ((w &&& 0xfc000000#32) == branchImmediateBase)

/-- **LOW-9**: full reachable code closure — `entryPC` is in `img`, every
    conditional/direct branch target resolves in `img`, AND every non-terminal
    instruction has its fallthrough `a + 4#64` in `img`. -/
def checkCodeClosedV3 (img : CodeImage) (entryPC : BitVec 64) : Bool :=
  checkCodeClosed img entryPC &&
  img.all fun (a, w) =>
    isNoFallthrough w || (lookupWord img (a + 4#64)).isSome

/-- **Canonical CT-S0 V3 (HIGH-N + HIGH-K + LOW-9 closed, NO `retPC`)**:
    Ties `img` to `step` via `ImageBoundV3` (stopping at ABI `ReturnFrom s`)
    and `checkCodeClosedV3`. -/
def CT_S0_V3 (cfg : GradeConfig) (img : CodeImage) (step : StepRel)
    (pubMem : Nat → Prop) (inv : State → Prop) (entryPC : BitVec 64) : Prop :=
  GradeConfig.Admissible cfg ∧
  img ≠ [] ∧
  (∃ s : State, inv s ∧ s.regs._PC = entryPC) ∧
  ImageBoundV3 img pubMem inv step ∧
  checkCodeClosedV3 img entryPC = true ∧
  checkSlsAtAddrV2 img = true ∧
  checkSpectreV1AtAddrV2 img = true ∧
  (cfg.csv2 = true ∧ checkBhbEntryV2 img entryPC = true) ∧
  (cfg.ssbs = true ∧ ∀ s : State, inv s → s.regs.PSTATE.SSBS = 0#1)


/-! ## HIGH-P (V4) Addition: Canonical `CT_S0_V4` (`x30 ∉ img` + `RunToReturn`) -/

/-- **Canonical CT-S0 V4 (HIGH-P closed)**: `CT_S0_V3` plus `x30 ∉ img` and
    a reachable `RunToReturn` (so `inv` cannot truncate `img` via `x30 := e+4`). -/
def CT_S0_V4 (cfg : GradeConfig) (img : CodeImage) (step : StepRel)
    (pubMem : Nat → Prop) (inv : State → Prop) (entryPC : BitVec 64) : Prop :=
  CT_S0_V3 cfg img step pubMem inv entryPC ∧
  (∀ s : State, inv s → lookupImgWord img s.regs.gpr[30] = none) ∧
  (∃ n s t obs, inv s ∧ s.regs._PC = entryPC ∧ RunToReturn step img s n s t obs)


/-! ## HIGH-Q (V5) Addition: Canonical `CT_S0_V5` (`∀-liveness`) -/

def CT_S0_V5 (cfg : GradeConfig) (img : CodeImage) (step : StepRel)
    (pubMem : Nat → Prop) (inv : State → Prop) (entryPC : BitVec 64) : Prop :=
  CT_S0_V4 cfg img step pubMem inv entryPC ∧
  (∀ s : State, inv s → ∃ n t obs, RunToReturn step img s n s t obs)

end CertiFFI.Grades
