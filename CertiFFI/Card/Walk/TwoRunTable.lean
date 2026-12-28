/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Grades.Interface.CT1
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycle
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Card.Rules.Release.Export.CT0LdpWord
public import IsaWitness.Release.Export.TwoRunRetWordP
public import CertiFFI.Card.Rules.Release.Export.TwoRunAluImm
public import CertiFFI.Card.Rules.Release.Export.TwoRunAluShift
public import CertiFFI.Card.Rules.Release.Export.TwoRunBranch
public import CertiFFI.Card.Rules.Release.Export.TwoRunLoad
public import CertiFFI.Card.Rules.Release.Export.TwoRunStore
public import IsaWitness.Release.Export.TwoRunDitEnvelope
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Frame

/-!
# `CertiFFI.Card.Walk.TwoRunTable`: narrow DIT classifier and two-run dispatch (D2907 Stage C)

Generic table mapping architectural AArch64 instruction words and `Listing.Op` forms to:
1. Their exact narrow CT1 classification (`CT1Class`): one of the 66 signed narrow-DIT rows
   (D2892, sha256 `9d59dd6802844a3da98c66c946504372a78c1f33659df5ee3def99c206fde4e3`) with
   exact non-UNDEF / non-CONSTRAINED-UNPREDICTABLE sub-encoding guards (`SubGuard`), or the
   D2909-segregated non-secret classes `publicConst` (64/32-bit `MOVZ`/`MOVN`/`MOVK`),
   `publicAddr` (`ADRP`/`ADR`), `control` (public-only branches and exact `RET X30`), and
   `envelope` (`MRS`/`MSR` on `DIT`/`SSBS` with `imm1 ∈ {0,1}`, and `SB`). All other words
   (including UNDEF/CU encodings, SVE/SME V1+V2, FP/SIMD, `UDIV`/`SDIV`) fail closed (`none`).
2. Universal soundness proofs over all `BitVec 32` (`classifyWord_noSveSme`,
   `classifyWord_noSveSmeV2`, `classifyWord_noFpSimd`, `classifyWord_notDiv`,
   `classifyWord_isDitWord`, `classifyWord_guard_ok`), closing F-CT1-CLS and CT2.R3/R4 vacuity.
3. Per-form two-run pairing lemmas dispatching `Listing.Text` + `Text.ValidAt` into CertiFFI's
   existing cycle-level `SPairM`, Grades `TwoRunStepFullP`/`TwoRunStepFullG`, and `CT0`/`CT0V`
   composition rules (`ct0_of_stepPair`, `ct0V_of_stepPairs`, `ct0V_chain`).
-/

open IsaWitness.Release.TwoRun.Dit (alu_inv ret_inv)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.TwoRunTable
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.TwoRun
open CertiFFI.Grades
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.TwoRunCycle
open CertiFFI.Card.Rules.Release.Export.CT0AluCard
open CertiFFI.Card.Walk.Listing
set_option autoImplicit false

/-! ## 1. Signed narrow DIT table (D2892), sub-encoding guards, and segregated CT1 classes -/

/-- Pinned sha256 digest of the 66-row signed narrow DIT table (`D2892`). -/
def ditTableSha256 : String :=
  "9d59dd6802844a3da98c66c946504372a78c1f33659df5ee3def99c206fde4e3"

/-- Non-UNDEF / non-CONSTRAINED-UNPREDICTABLE sub-encoding guard for a signed DIT mask row. -/
inductive SubGuard where
  | none
  | logicalShift
  | addSubShift
  | addExt
  | logImm64
  | logImm32
  | ldpNoWb
  | ldpWb
  | stpWb
  | singleWb
  deriving DecidableEq, Repr

/-- Highest set bit index of a 7-bit unsigned value (returns 0 if input is 0). -/
def highestSetBit7 (x : Nat) : Nat :=
  if x ≥ 64 then 6
  else if x ≥ 32 then 5
  else if x ≥ 16 then 4
  else if x ≥ 8 then 3
  else if x ≥ 4 then 2
  else if x ≥ 2 then 1
  else 0

/-- Exact Arm ARM `DecodeBitMasks` validity predicate (rejects reserved UNDEF `(N, imms)`). -/
def decodeBitmasksValid (nBit imms : Nat) (is64 : Bool) : Bool :=
  if !is64 && nBit != 0 then false
  else
    let combined := (nBit * 64) + ((63 - (imms % 64)) % 64)
    if combined == 0 then false
    else
      let highest := highestSetBit7 combined
      if highest < 1 then false
      else
        let levels := (1 <<< highest) - 1
        (imms &&& levels) != levels

/-- Evaluate a `SubGuard` on a 32-bit instruction word (O(1) bitwise check). -/
def SubGuard.ok (g : SubGuard) (w : BitVec 32) : Bool :=
  match g with
  | .none => true
  | .logicalShift =>
    let sf := w.getLsbD 31
    let imm6Hi := w.getLsbD 15
    !(!sf && imm6Hi)
  | .addSubShift =>
    let sf := w.getLsbD 31
    let imm6Hi := w.getLsbD 15
    let shift := (w >>> 22) &&& 3#32
    (shift != 3#32) && !(!sf && imm6Hi)
  | .addExt =>
    let imm3 := (w >>> 10) &&& 7#32
    imm3.toNat ≤ 4
  | .logImm64 =>
    let nBit := ((w >>> 22) &&& 1#32).toNat
    let imms := ((w >>> 10) &&& 0x3F#32).toNat
    decodeBitmasksValid nBit imms true
  | .logImm32 =>
    let nBit := ((w >>> 22) &&& 1#32).toNat
    let imms := ((w >>> 10) &&& 0x3F#32).toNat
    decodeBitmasksValid nBit imms false
  | .ldpNoWb =>
    let rt := w &&& 0x1F#32
    let rt2 := (w >>> 10) &&& 0x1F#32
    rt != rt2
  | .ldpWb =>
    let rt := w &&& 0x1F#32
    let rn := (w >>> 5) &&& 0x1F#32
    let rt2 := (w >>> 10) &&& 0x1F#32
    (rt != rt2) && (rn == 31#32 || (rt != rn && rt2 != rn))
  | .stpWb =>
    let rt := w &&& 0x1F#32
    let rn := (w >>> 5) &&& 0x1F#32
    let rt2 := (w >>> 10) &&& 0x1F#32
    rn == 31#32 || (rt != rn && rt2 != rn)
  | .singleWb =>
    let rt := w &&& 0x1F#32
    let rn := (w >>> 5) &&& 0x1F#32
    rn == 31#32 || rt != rn

/-- A single signed narrow DIT mask/value entry (1-indexed row id from D2892) with sub-guard. -/
structure DitRow where
  id : Nat
  mask : BitVec 32
  matchVal : BitVec 32
  guard : SubGuard := .none
  deriving DecidableEq, Repr

/-- Exact bitmask + non-UNDEF/non-CU guard check for a signed DIT row. -/
def DitRow.matches (r : DitRow) (w : BitVec 32) : Bool :=
  (w &&& r.mask) == r.matchVal && r.guard.ok w

/-- The 66 signed narrow DIT rows from D2892 (all `ACCEPT`, with exact non-UNDEF/CU guards). -/
def ditRows : List DitRow := [
  ⟨1, 0xFFC00000#32, 0xA9400000#32, .ldpNoWb⟩, -- 1: LDP (64-bit, signed offset)
  ⟨2, 0x7F200000#32, 0x2A200000#32, .logicalShift⟩, -- 2: ORN (shifted register)
  ⟨3, 0x7F200000#32, 0x0A200000#32, .logicalShift⟩, -- 3: BIC (shifted register)
  ⟨4, 0x7F200000#32, 0x0A000000#32, .logicalShift⟩, -- 4: AND (shifted register)
  ⟨5, 0x7F200000#32, 0x2A000000#32, .logicalShift⟩, -- 5: ORR (shifted register)
  ⟨6, 0x7F200000#32, 0x4B000000#32, .addSubShift⟩, -- 6: SUB (shifted register)
  ⟨7, 0x7F200000#32, 0x0B000000#32, .addSubShift⟩, -- 7: ADD (shifted register)
  ⟨8, 0xFFC00000#32, 0xD3400000#32, .none⟩, -- 8: UBFM (64-bit; incl. LSR/LSL/UBFX/UBFIZ)
  ⟨9, 0x7FC00000#32, 0x29000000#32, .none⟩, -- 9: STP (signed offset)
  ⟨10, 0x7FC00000#32, 0x29800000#32, .stpWb⟩, -- 10: STP (pre-index)
  ⟨11, 0x7FC00000#32, 0x28800000#32, .stpWb⟩, -- 11: STP (post-index)
  ⟨12, 0x7FC00000#32, 0x28C00000#32, .ldpWb⟩, -- 12: LDP (post-index)
  ⟨13, 0x7FC00000#32, 0x29C00000#32, .ldpWb⟩, -- 13: LDP (pre-index)
  ⟨14, 0xFFC00000#32, 0x29400000#32, .ldpNoWb⟩, -- 14: LDP (32-bit, signed offset)
  ⟨15, 0x7F200000#32, 0x6B000000#32, .addSubShift⟩, -- 15: SUBS (shifted register)
  ⟨16, 0x7F800000#32, 0x11000000#32, .none⟩, -- 16: ADD (immediate)
  ⟨17, 0x7FE00000#32, 0x0B200000#32, .addExt⟩, -- 17: ADD (extended register)
  ⟨18, 0x7F800000#32, 0x31000000#32, .none⟩, -- 18: ADDS (immediate)
  ⟨19, 0x7F200000#32, 0x2B000000#32, .addSubShift⟩, -- 19: ADDS (shifted register)
  ⟨20, 0x7F800000#32, 0x51000000#32, .none⟩, -- 20: SUB (immediate)
  ⟨21, 0x7F800000#32, 0x71000000#32, .none⟩, -- 21: SUBS (immediate)
  ⟨22, 0x7FE0FC00#32, 0x1A000000#32, .none⟩, -- 22: ADC
  ⟨23, 0x7FE0FC00#32, 0x3A000000#32, .none⟩, -- 23: ADCS
  ⟨24, 0x7FE0FC00#32, 0x5A000000#32, .none⟩, -- 24: SBC
  ⟨25, 0x7FE0FC00#32, 0x7A000000#32, .none⟩, -- 25: SBCS
  ⟨26, 0x7FE08000#32, 0x1B000000#32, .none⟩, -- 26: MADD
  ⟨27, 0xFFE0FC00#32, 0x9BC07C00#32, .none⟩, -- 27: UMULH
  ⟨28, 0xFF800000#32, 0x92000000#32, .logImm64⟩, -- 28: AND (immediate, 64-bit)
  ⟨29, 0xFFC00000#32, 0x12000000#32, .logImm32⟩, -- 29: AND (immediate, 32-bit)
  ⟨30, 0x7F200000#32, 0x6A000000#32, .logicalShift⟩, -- 30: ANDS (shifted register)
  ⟨31, 0xFF800000#32, 0xB2000000#32, .logImm64⟩, -- 31: ORR (immediate, 64-bit)
  ⟨32, 0xFFC00000#32, 0x32000000#32, .logImm32⟩, -- 32: ORR (immediate, 32-bit)
  ⟨33, 0xFF800000#32, 0xD2000000#32, .logImm64⟩, -- 33: EOR (immediate, 64-bit)
  ⟨34, 0xFFC00000#32, 0x52000000#32, .logImm32⟩, -- 34: EOR (immediate, 32-bit)
  ⟨35, 0x7F200000#32, 0x4A000000#32, .logicalShift⟩, -- 35: EOR (shifted register)
  ⟨36, 0xFFE08000#32, 0x53000000#32, .none⟩, -- 36: UBFM (32-bit; incl. LSR/LSL/UBFX/UBFI...
  ⟨37, 0xFFC00000#32, 0x93400000#32, .none⟩, -- 37: SBFM (64-bit; incl. ASR/SBFX/SBFIZ/SXTW)
  ⟨38, 0xFFE08000#32, 0x13000000#32, .none⟩, -- 38: SBFM (32-bit; incl. ASR/SBFX/SBFIZ)
  ⟨39, 0xFFC00000#32, 0xB3400000#32, .none⟩, -- 39: BFM (64-bit; incl. BFI/BFXIL)
  ⟨40, 0xFFE08000#32, 0x33000000#32, .none⟩, -- 40: BFM (32-bit; incl. BFI/BFXIL)
  ⟨41, 0xFFE00000#32, 0x93C00000#32, .none⟩, -- 41: EXTR (64-bit; incl. ROR immediate)
  ⟨42, 0xFFE08000#32, 0x13800000#32, .none⟩, -- 42: EXTR (32-bit; incl. ROR immediate)
  ⟨43, 0xFFFFFC00#32, 0xDAC00C00#32, .none⟩, -- 43: REV (64-bit)
  ⟨44, 0xFFFFFC00#32, 0x5AC00800#32, .none⟩, -- 44: REV (32-bit)
  ⟨45, 0xFFFFFC00#32, 0xDAC00800#32, .none⟩, -- 45: REV32 (64-bit, via L41104)
  ⟨46, 0x7FE0FC00#32, 0x1AC02000#32, .none⟩, -- 46: LSLV
  ⟨47, 0x7FE0FC00#32, 0x1AC02400#32, .none⟩, -- 47: LSRV
  ⟨48, 0x7FE0FC00#32, 0x1AC02C00#32, .none⟩, -- 48: RORV
  ⟨49, 0x7FE00C00#32, 0x1A800000#32, .none⟩, -- 49: CSEL
  ⟨50, 0x7FE00C00#32, 0x1A800400#32, .none⟩, -- 50: CSINC
  ⟨51, 0x7FE00C00#32, 0x5A800000#32, .none⟩, -- 51: CSINV
  ⟨52, 0x7FE00C00#32, 0x5A800400#32, .none⟩, -- 52: CSNEG
  ⟨53, 0xBFC00000#32, 0xB9400000#32, .none⟩, -- 53: LDR (immediate, unsigned offset)
  ⟨54, 0xBFE00C00#32, 0xB8400C00#32, .singleWb⟩, -- 54: LDR (immediate, pre-index)
  ⟨55, 0xBFE00C00#32, 0xB8400400#32, .singleWb⟩, -- 55: LDR (immediate, post-index)
  ⟨56, 0xFFC00000#32, 0x39400000#32, .none⟩, -- 56: LDRB (immediate, unsigned offset)
  ⟨57, 0xFFE00C00#32, 0x38400C00#32, .singleWb⟩, -- 57: LDRB (immediate, pre-index)
  ⟨58, 0xFFE00C00#32, 0x38400400#32, .singleWb⟩, -- 58: LDRB (immediate, post-index)
  ⟨59, 0xBFE00C00#32, 0xB8400000#32, .none⟩, -- 59: LDUR
  ⟨60, 0xBFC00000#32, 0xB9000000#32, .none⟩, -- 60: STR (immediate, unsigned offset)
  ⟨61, 0xBFE00C00#32, 0xB8000C00#32, .singleWb⟩, -- 61: STR (immediate, pre-index)
  ⟨62, 0xBFE00C00#32, 0xB8000400#32, .singleWb⟩, -- 62: STR (immediate, post-index)
  ⟨63, 0xFFC00000#32, 0x39000000#32, .none⟩, -- 63: STRB (immediate, unsigned offset)
  ⟨64, 0xFFE00C00#32, 0x38000C00#32, .singleWb⟩, -- 64: STRB (immediate, pre-index)
  ⟨65, 0xFFE00C00#32, 0x38000400#32, .singleWb⟩, -- 65: STRB (immediate, post-index)
  ⟨66, 0xBFE00C00#32, 0xB8000000#32, .none⟩  -- 66: STUR
]

/-- Segregated CT1 architectural word class (D2892 narrow DIT + D2909 non-secret classes). -/
inductive CT1Class where
  | dit (rowId : Nat)
  | publicConst
  | publicAddr
  | control
  | envelope
  deriving DecidableEq, Repr

/-- A classification rule associating a `(mask, matchVal, guard)` pattern with a `CT1Class`. -/
structure ClassRule where
  cls : CT1Class
  mask : BitVec 32
  matchVal : BitVec 32
  guard : SubGuard := .none
  deriving DecidableEq, Repr

/-- Exact bitmask + sub-encoding guard check for a classification rule. -/
def ClassRule.matches (r : ClassRule) (w : BitVec 32) : Bool :=
  (w &&& r.mask) == r.matchVal && r.guard.ok w

/-- Segregated non-DIT architectural rules (D2909): split 64/32-bit immediate-only public
constants (excluding UNDEF 32-bit `hw >= 2`), PC-relative public addresses, public-only control
flow (exact `RET X30`), and DIT/SSBS/SB envelope ops (`imm1 ∈ {0,1}`). -/
def segregatedRules : List ClassRule := [
  ⟨.publicConst, 0xFF800000#32, 0xD2800000#32, .none⟩, -- MOVZ 64-bit
  ⟨.publicConst, 0xFFC00000#32, 0x52800000#32, .none⟩, -- MOVZ 32-bit
  ⟨.publicConst, 0xFF800000#32, 0x92800000#32, .none⟩, -- MOVN 64-bit
  ⟨.publicConst, 0xFFC00000#32, 0x12800000#32, .none⟩, -- MOVN 32-bit
  ⟨.publicConst, 0xFF800000#32, 0xF2800000#32, .none⟩, -- MOVK 64-bit
  ⟨.publicConst, 0xFFC00000#32, 0x72800000#32, .none⟩, -- MOVK 32-bit
  ⟨.publicAddr, 0x9F000000#32, 0x90000000#32, .none⟩, -- ADRP
  ⟨.publicAddr, 0x9F000000#32, 0x10000000#32, .none⟩, -- ADR
  ⟨.control, 0xFC000000#32, (0x14#32 <<< 24), .none⟩, -- B
  ⟨.control, 0xFC000000#32, 0x94000000#32, .none⟩, -- BL
  ⟨.control, 0xFF000010#32, 0x54000000#32, .none⟩, -- B.cond
  ⟨.control, 0x7F000000#32, 0x34000000#32, .none⟩, -- CBZ
  ⟨.control, 0x7F000000#32, 0x35000000#32, .none⟩, -- CBNZ
  ⟨.control, 0x7F000000#32, 0x36000000#32, .none⟩, -- TBZ
  ⟨.control, 0x7F000000#32, 0x37000000#32, .none⟩, -- TBNZ
  ⟨.control, 0xFFFFFFFF#32, 0xD65F03C0#32, .none⟩, -- RET X30
  ⟨.envelope, 0xFFFFFFE0#32, 0xD53B42A0#32, .none⟩, -- MRS DIT
  ⟨.envelope, 0xFFFFFFE0#32, 0xD51B42A0#32, .none⟩, -- MSR DIT
  ⟨.envelope, 0xFFFFFEFF#32, 0xD503405F#32, .none⟩, -- MSR DIT #imm
  ⟨.envelope, 0xFFFFFFE0#32, 0xD53B42C0#32, .none⟩, -- MRS SSBS
  ⟨.envelope, 0xFFFFFFE0#32, 0xD51B42C0#32, .none⟩, -- MSR SSBS
  ⟨.envelope, 0xFFFFFEFF#32, 0xD503403F#32, .none⟩, -- MSR SSBS #imm
  ⟨.envelope, 0xFFFFFFFF#32, 0xD50330FF#32, .none⟩  -- SB
]

/-- Complete ordered classification table (66 signed DIT rows + 23 segregated rules). -/
def allClassRules : List ClassRule :=
  ditRows.map (fun r => ⟨.dit r.id, r.mask, r.matchVal, r.guard⟩) ++ segregatedRules

/-- Narrow fail-closed CT1 word classifier: returns `some cls` iff `w` matches a signed DIT row
(incl. its non-UNDEF/CU guard) or a segregated public/control/envelope rule; `none` otherwise. -/
def classifyWord (w : BitVec 32) : Option CT1Class :=
  (allClassRules.find? (fun r => r.matches w)).map (·.cls)

/-- Decidable admissibility check for a 32-bit instruction word in a CT1 DIT window. -/
def isAdmissibleCT1Word (w : BitVec 32) : Bool :=
  (classifyWord w).isSome

/-- Classify a decoded `Listing.Op` via its canonical 32-bit encoding. -/
def classifyOp (op : Listing.Op) : Option CT1Class :=
  classifyWord op.encode

/-- At any validated listing site, classifying the stored word equals classifying `op`. -/
theorem classifyWord_eq_classifyOp {t : Listing.Text} {i : Nat} (hv : t.ValidAt i) :
    classifyWord (t.words i) = classifyOp (t.op i) := by
  rw [← hv.encoded]; rfl

/-! ## 2. Universal soundness proofs over all 32-bit words (closing F-CT1-CLS & R3/R4 vacuity) -/

/-- Two bitmask rules whose masked values differ on their common mask bits are disjoint
for every 32-bit word. -/
theorem mask_disjoint {m1 v1 m2 v2 : BitVec 32}
    (h : (v1 &&& (m1 &&& m2)) ≠ (v2 &&& (m1 &&& m2))) :
    ∀ w : BitVec 32, (w &&& m1) = v1 → (w &&& m2) ≠ v2 := by
  intro w h1 h2
  apply h
  rw [← h1, ← h2]
  ext i hi
  simp only [BitVec.getElem_and]
  cases w[i] <;> cases m1[i] <;> cases m2[i] <;> rfl

/-- Check that a rule's masked pattern is disjoint from `(m2, v2)`. -/
def ruleDisjointFrom (r : ClassRule) (m2 v2 : BitVec 32) : Bool :=
  (r.matchVal &&& (r.mask &&& m2)) != (v2 &&& (r.mask &&& m2))

/-- Check that the pattern of `r` lies inside one group of `CertiFFI.Grades.ditGroups`. -/
def ruleInDitGroup (r : ClassRule) : Bool :=
  CertiFFI.Grades.ditGroups.any fun g => (r.mask &&& g.1) == g.1 && (r.matchVal &&& g.1) == g.2

/-- Check that `r` matches no system instruction, or that its pattern lies inside one group of
`CertiFFI.Grades.sysGroups`. -/
def ruleSysAllowed (r : ClassRule) : Bool :=
  ruleDisjointFrom r 0xff800000#32 0xd5000000#32 ||
  CertiFFI.Grades.sysGroups.any fun g => (r.mask &&& g.1) == g.1 && (r.matchVal &&& g.1) == g.2

/-- Check that every `op0 : BitVec 4` compatible with `r` is non-FP/SIMD (CT2.R3 vacuity). -/
def ruleOp0NoFpSimd (r : ClassRule) : Bool :=
  (List.finRange 16).all fun k =>
    let op0 : BitVec 32 := BitVec.ofNat 32 k.val
    let m := r.mask &&& 0x1E000000#32
    let compat := (r.matchVal &&& m) == ((op0 <<< 25) &&& m)
    !compat ||
      !((op0 == 0x7#32) || (op0 == 0xf#32) ||
        (((op0 >>> 1) &&& 0x1#32) == 0x1#32 &&
         ((op0 &&& 0x7#32) == 0x4#32 || (op0 &&& 0x7#32) == 0x6#32)))

private theorem allRules_disjoint_sve :
    allClassRules.all (fun r => ruleDisjointFrom r 0x1E000000#32 (0x2#32 <<< 25)) = true := by
  decide +kernel

private theorem allRules_disjoint_sme_op0 :
    allClassRules.all (fun r => ruleDisjointFrom r 0x1E000000#32 0x0#32) = true := by
  decide +kernel

private theorem allRules_disjoint_sme :
    allClassRules.all (fun r => ruleDisjointFrom r 0xFFFFF0FF#32 0xD503407F#32) = true := by
  decide +kernel

private theorem allRules_disjoint_div :
    allClassRules.all (fun r => ruleDisjointFrom r 0x7FE0F800#32 0x1AC00800#32) = true := by
  decide +kernel

private theorem allRules_inDitGroup :
    allClassRules.all ruleInDitGroup = true := by
  decide +kernel

private theorem allRules_disjoint_swap :
    allClassRules.all (fun r =>
      CertiFFI.Grades.swapGroups.all fun g => ruleDisjointFrom r g.1 g.2) = true := by
  decide +kernel

private theorem allRules_sysAllowed :
    allClassRules.all ruleSysAllowed = true := by
  decide +kernel

private theorem allRules_op0_noFpSimd :
    allClassRules.all ruleOp0NoFpSimd = true := by
  decide +kernel

private theorem ditRows_length : ditRows.length = 66 := by decide +kernel

/-- Every word admitted by `classifyWord` matches a rule in `allClassRules` AND satisfies its
non-UNDEF / non-CU `SubGuard`. -/
theorem classifyWord_guard_ok {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) :
    ∃ r ∈ allClassRules, r.cls = c ∧ (w &&& r.mask) = r.matchVal ∧ r.guard.ok w = true := by
  unfold classifyWord at h
  cases hf : allClassRules.find? (fun r => r.matches w) with
  | none => simp [hf] at h
  | some r =>
    simp [hf] at h
    have hm : r.matches w = true := List.find?_some (p := fun r : ClassRule => r.matches w) hf
    unfold ClassRule.matches at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨r, List.mem_of_find?_eq_some hf, h, hm.1, hm.2⟩

private theorem classifyWord_exists_rule {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) :
    ∃ r ∈ allClassRules, r.cls = c ∧ (w &&& r.mask) = r.matchVal := by
  obtain ⟨r, hr, hc, hm, _⟩ := classifyWord_guard_ok h
  exact ⟨r, hr, hc, hm⟩

private theorem extract_op0_eq_mask (w : BitVec 32) :
    ((w >>> 25) &&& 0xf#32) = 0x2#32 ↔ (w &&& 0x1E000000#32) = (0x2#32 <<< 25) := by
  constructor
  · intro h
    ext i hi
    have hbit : ∀ j : Nat, (hj : j < 4) → w[j + 25]'(by omega) = (0x2#32)[j]'(by omega) := by
      intro j hj
      have e := congrArg (fun v : BitVec 32 => v[j]'(by omega)) h
      have hmask : (0xf#32)[j]'(by omega) = true := by
        have h : ∀ k : Fin 4, (0xf#32).getLsbD k.val = true := by decide
        rw [← BitVec.getLsbD_eq_getElem (by omega)]
        exact h ⟨j, hj⟩
      rw [← BitVec.getLsbD_eq_getElem (by omega)]
      simpa [BitVec.getElem_and, BitVec.getElem_ushiftRight, Nat.add_comm, hmask] using e
    by_cases hrange : 25 ≤ i ∧ i < 29
    · have hj : i - 25 < 4 := by omega
      have e := hbit (i - 25) hj
      simp only [BitVec.getElem_and]
      have hm1 : (0x1E000000#32)[i]'hi = true := by
        have h : ∀ k : Fin 32, 25 ≤ k.val ∧ k.val < 29 →
            (0x1E000000#32).getLsbD k.val = true := by decide
        rw [← BitVec.getLsbD_eq_getElem hi]
        exact h ⟨i, hi⟩ hrange
      have hv : (0x2#32)[i - 25]'(by omega) = ((0x2#32 <<< 25))[i]'hi := by
        have h : ∀ k : Fin 32, 25 ≤ k.val ∧ k.val < 29 →
            (0x2#32).getLsbD (k.val - 25) = (0x2#32 <<< 25).getLsbD k.val := by decide
        rw [← BitVec.getLsbD_eq_getElem (by omega), ← BitVec.getLsbD_eq_getElem hi]
        exact h ⟨i, hi⟩ hrange
      rw [hm1, Bool.and_true, ← hv, ← e]
      congr 1; omega
    · have hm0 : (0x1E000000#32)[i]'hi = false := by
        have : ∀ k : Fin 32, ¬(25 ≤ k.val ∧ k.val < 29) →
            (0x1E000000#32)[k.val]'k.isLt = false := by
          decide
        exact this ⟨i, hi⟩ hrange
      have hv0 : ((0x2#32 <<< 25))[i]'hi = false := by
        have : ∀ k : Fin 32, ¬(25 ≤ k.val ∧ k.val < 29) →
            (0x2#32 <<< 25)[k.val]'k.isLt = false := by
          decide
        exact this ⟨i, hi⟩ hrange
      rw [BitVec.getElem_and, hm0, Bool.and_false, hv0]
  · intro h
    ext i hi
    by_cases hlt : i < 4
    · have e := congrArg (fun v : BitVec 32 => v[i + 25]'(by omega)) h
      have hm1 : (0x1E000000#32)[i + 25]'(by omega) = true := by
        have h : ∀ k : Fin 4, (0x1E000000#32).getLsbD (k.val + 25) = true := by decide
        rw [← BitVec.getLsbD_eq_getElem (by omega)]
        exact h ⟨i, hlt⟩
      have hm2 : (0xf#32)[i]'hi = true := by
        have h : ∀ k : Fin 4, (0xf#32).getLsbD k.val = true := by decide
        rw [← BitVec.getLsbD_eq_getElem hi]
        exact h ⟨i, hlt⟩
      have hv : ((0x2#32 <<< 25))[i + 25]'(by omega) = (0x2#32)[i]'hi := by
        have h : ∀ k : Fin 4,
            (0x2#32 <<< 25).getLsbD (k.val + 25) = (0x2#32).getLsbD k.val := by decide
        rw [← BitVec.getLsbD_eq_getElem (by omega), ← BitVec.getLsbD_eq_getElem hi]
        exact h ⟨i, hlt⟩
      simp only [BitVec.getElem_and, hm1, Bool.and_true] at e
      simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, hm2, Bool.and_true]
      rw [show 25 + i = i + 25 by omega, BitVec.getLsbD_eq_getElem (by omega), e, hv]
    · have hm0 : (0xf#32)[i]'hi = false := by
        have : ∀ k : Fin 32, ¬(k.val < 4) → (0xf#32)[k.val]'k.isLt = false := by decide
        exact this ⟨i, hi⟩ hlt
      have hv0 : (0x2#32)[i]'hi = false := by
        have : ∀ k : Fin 32, ¬(k.val < 4) → (0x2#32)[k.val]'k.isLt = false := by decide
        exact this ⟨i, hi⟩ hlt
      rw [BitVec.getElem_and, hm0, Bool.and_false, hv0]

private theorem extract_op0_eq_zero (w : BitVec 32) :
    ((w >>> 25) &&& 0xf#32) = 0x0#32 → (w &&& 0x1E000000#32) = 0x0#32 := by
  intro h
  ext i hi
  by_cases hrange : 25 ≤ i ∧ i < 29
  · have hj : i - 25 < 4 := by omega
    have e := congrArg (fun v : BitVec 32 => v[i - 25]'(by omega)) h
    have hm1 : (0x1E000000#32)[i]'hi = true := by
      have hf : ∀ k : Fin 32, 25 ≤ k.val ∧ k.val < 29 →
          (0x1E000000#32).getLsbD k.val = true := by decide
      rw [← BitVec.getLsbD_eq_getElem hi]; exact hf ⟨i, hi⟩ hrange
    have hm2 : (0xf#32)[i - 25]'(by omega) = true := by
      have hf : ∀ k : Fin 4, (0xf#32).getLsbD k.val = true := by decide
      rw [← BitVec.getLsbD_eq_getElem (by omega)]; exact hf ⟨i - 25, hj⟩
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, hm2, Bool.and_true,
      BitVec.getElem_zero] at e
    have eidx : 25 + (i - 25) = i := by omega
    rw [eidx, BitVec.getLsbD_eq_getElem hi] at e
    simp [BitVec.getElem_and, hm1, e]
  · have hm0 : (0x1E000000#32)[i]'hi = false := by
      have hf : ∀ k : Fin 32, ¬(25 ≤ k.val ∧ k.val < 29) →
          (0x1E000000#32).getLsbD k.val = false := by decide
      rw [← BitVec.getLsbD_eq_getElem hi]; exact hf ⟨i, hi⟩ hrange
    simp [BitVec.getElem_and, hm0]

/-- Every word admitted by `classifyWord` is universally non-SVE and non-SME (V1). -/
theorem classifyWord_noSveSme {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : CertiFFI.Grades.isSveSmeWord w = false := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  have hsve := List.all_eq_true.mp allRules_disjoint_sve r hr
  have hsme := List.all_eq_true.mp allRules_disjoint_sme r hr
  simp only [ruleDisjointFrom, bne_iff_ne] at hsve hsme
  have h1 : (w &&& 0x1E000000#32) ≠ (0x2#32 <<< 25) := mask_disjoint hsve w hmatch
  have h2 : (w &&& 0xFFFFF0FF#32) ≠ 0xD503407F#32 := mask_disjoint hsme w hmatch
  have h1' : ((w >>> 25) &&& 0xf#32) ≠ 0x2#32 := fun e => h1 ((extract_op0_eq_mask w).mp e)
  unfold CertiFFI.Grades.isSveSmeWord
  simp [h1', h2]

/-- Every word admitted by `classifyWord` is universally non-SVE and non-SME (V2, incl. SME
data-processing `op0 = 0x0`, matching `CT1V3`/`CT1V4`/`CT1V5` and CT2.R4). -/
theorem classifyWord_noSveSmeV2 {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : CertiFFI.Grades.isSveSmeWordV2 w = false := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  have hsve := List.all_eq_true.mp allRules_disjoint_sve r hr
  have hsme0 := List.all_eq_true.mp allRules_disjoint_sme_op0 r hr
  have hsme := List.all_eq_true.mp allRules_disjoint_sme r hr
  simp only [ruleDisjointFrom, bne_iff_ne] at hsve hsme0 hsme
  have h1 : (w &&& 0x1E000000#32) ≠ (0x2#32 <<< 25) := mask_disjoint hsve w hmatch
  have h0 : (w &&& 0x1E000000#32) ≠ 0x0#32 := mask_disjoint hsme0 w hmatch
  have h2 : (w &&& 0xFFFFF0FF#32) ≠ 0xD503407F#32 := mask_disjoint hsme w hmatch
  have h1' : ((w >>> 25) &&& 0xf#32) ≠ 0x2#32 := fun e => h1 ((extract_op0_eq_mask w).mp e)
  have h0' : ((w >>> 25) &&& 0xf#32) ≠ 0x0#32 := fun e => h0 (extract_op0_eq_zero w e)
  unfold CertiFFI.Grades.isSveSmeWordV2
  simp [h1', h0', h2]

/-- Every word admitted by `classifyWord` is universally neither `UDIV` nor `SDIV`. -/
theorem classifyWord_notDiv {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : (w &&& 0x7fe0f800#32) ≠ 0x1ac00800#32 := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  have hdiv := List.all_eq_true.mp allRules_disjoint_div r hr
  simp only [ruleDisjointFrom, bne_iff_ne] at hdiv
  exact mask_disjoint hdiv w hmatch

private theorem op0_shift_compat (w rmask rval : BitVec 32)
    (hmatch : (w &&& rmask) = rval) :
    (rval &&& (rmask &&& 0x1E000000#32)) =
      ((((w >>> 25) &&& 0xf#32) <<< 25) &&& (rmask &&& 0x1E000000#32)) := by
  rw [← hmatch]
  ext i hi
  by_cases hrange : 25 ≤ i ∧ i < 29
  · have hm1 : (0x1E000000#32)[i]'hi = true := by
      have h : ∀ k : Fin 32, 25 ≤ k.val ∧ k.val < 29 →
          (0x1E000000#32)[k.val]'k.isLt = true := by decide
      exact h ⟨i, hi⟩ hrange
    have hm2 : (0xf#32)[i - 25]'(by omega) = true := by
      have h : ∀ k : Fin 32, 25 ≤ k.val ∧ k.val < 29 →
          (0xf#32).getLsbD (k.val - 25) = true := by decide
      rw [← BitVec.getLsbD_eq_getElem (by omega)]
      exact h ⟨i, hi⟩ hrange
    have hge : ¬(i < 25) := by omega
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
      hm1, hge, decide_false, Bool.not_false, Bool.true_and, hm2, Bool.and_true]
    have eidx : 25 + (i - 25) = i := by omega
    rw [eidx, BitVec.getLsbD_eq_getElem hi]
    cases rmask[i] <;> simp
  · have hm0 : (0x1E000000#32)[i]'hi = false := by
      have h : ∀ k : Fin 32, ¬(25 ≤ k.val ∧ k.val < 29) →
          (0x1E000000#32)[k.val]'k.isLt = false := by decide
      exact h ⟨i, hi⟩ hrange
    simp [BitVec.getElem_and, hm0]

/-- No word admitted by `classifyWord` is in `swapGroups` (`CAS`, `CASP`, `SWP`, `CAST`, `CASPT`,
`SWPT`). -/
theorem classifyWord_notSwap {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : CertiFFI.Grades.isSwapWord w = false := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  have hall : (CertiFFI.Grades.swapGroups.all fun g => ruleDisjointFrom r g.1 g.2) = true :=
    List.all_eq_true.mp allRules_disjoint_swap r hr
  refine List.any_eq_false.mpr fun g hg => ?_
  have hd := List.all_eq_true.mp hall g hg
  simp only [ruleDisjointFrom, bne_iff_ne] at hd
  simpa using mask_disjoint hd w hmatch

/-- Every word admitted by `classifyWord` lies in one of the groups of `ditGroups` and in none of
`swapGroups`. -/
theorem classifyWord_inDitGroup {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : CertiFFI.Grades.inDitGroup w = true := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  obtain ⟨g, hg, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp allRules_inDitGroup r hr)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  simp only [CertiFFI.Grades.inDitGroup, classifyWord_notSwap h, Bool.not_false, Bool.and_true]
  refine List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr ?_⟩
  rw [← hc.2, ← hmatch, BitVec.and_assoc, hc.1]

/-- A system instruction admitted by `classifyWord` is in `sysGroups`. -/
theorem classifyWord_sysAllowed {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) (hsys : (w &&& 0xff800000#32) = 0xd5000000#32) :
    CertiFFI.Grades.isAllowedSysWord w = true := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp allRules_sysAllowed r hr) with hd | ha
  · simp only [ruleDisjointFrom, bne_iff_ne] at hd
    exact absurd hsys (mask_disjoint hd w hmatch)
  · obtain ⟨g, hg, hc⟩ := List.any_eq_true.mp ha
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr ?_⟩
    rw [← hc.2, ← hmatch, BitVec.and_assoc, hc.1]

/-- Every word admitted by `classifyWord` refines `CertiFFI.Grades.isDitWord w = true`. -/
theorem classifyWord_isDitWord {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : CertiFFI.Grades.isDitWord w = true := by
  unfold CertiFFI.Grades.isDitWord
  rw [if_neg (by simp [classifyWord_noSveSme h]), if_neg]
  · exact classifyWord_inDitGroup h
  · intro hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    simp [classifyWord_sysAllowed h hs.1] at hs

private theorem bit26_of_op0 (w : BitVec 32) :
    ((w >>> 26) &&& 0x1#32) = (((w >>> 25) &&& 0xf#32) >>> 1 &&& 0x1#32) := by
  ext i hi
  by_cases h0 : i = 0
  · subst h0
    rw [← BitVec.getLsbD_eq_getElem (by omega : 0 < 32),
        ← BitVec.getLsbD_eq_getElem (by omega : 0 < 32)]
    simp [BitVec.getLsbD_and]
  · have hm0 : (0x1#32)[i]'hi = false := by
      have h : ∀ k : Fin 32, k.val ≠ 0 → (0x1#32).getLsbD k.val = false := by decide
      rw [← BitVec.getLsbD_eq_getElem hi]
      exact h ⟨i, hi⟩ h0
    simp [BitVec.getElem_and, hm0]

private theorem low3_of_op0 (w : BitVec 32) :
    ((w >>> 25) &&& 0x7#32) = (((w >>> 25) &&& 0xf#32) &&& 0x7#32) := by
  ext i hi
  by_cases hlt : i < 3
  · have hm1 : (0x7#32)[i]'hi = true := by
      have h : ∀ k : Fin 3, (0x7#32).getLsbD k.val = true := by decide
      rw [← BitVec.getLsbD_eq_getElem hi]; exact h ⟨i, hlt⟩
    have hm2 : (0xf#32)[i]'hi = true := by
      have h : ∀ k : Fin 3, (0xf#32).getLsbD k.val = true := by decide
      rw [← BitVec.getLsbD_eq_getElem hi]; exact h ⟨i, hlt⟩
    simp [BitVec.getElem_and, hm1, hm2]
  · have hm0 : (0x7#32)[i]'hi = false := by
      have h : ∀ k : Fin 32, ¬(k.val < 3) → (0x7#32).getLsbD k.val = false := by decide
      rw [← BitVec.getLsbD_eq_getElem hi]; exact h ⟨i, hi⟩ hlt
    simp [BitVec.getElem_and, hm0]

/-- Every word admitted by `classifyWord` is universally non-FP/SIMD (CT2.R3 vacuity). -/
theorem classifyWord_noFpSimd {w : BitVec 32} {c : CT1Class}
    (h : classifyWord w = some c) : CertiFFI.Grades.isFpSimdWord w = false := by
  obtain ⟨r, hr, _, hmatch⟩ := classifyWord_exists_rule h
  have hall := List.all_eq_true.mp allRules_op0_noFpSimd r hr
  have hklt : ((w >>> 25) &&& 0xf#32).toNat < 16 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  let k : Fin 16 := ⟨((w >>> 25) &&& 0xf#32).toNat, hklt⟩
  have hk := List.all_eq_true.mp hall k (List.mem_finRange k)
  have hbv : BitVec.ofNat 32 k.val = ((w >>> 25) &&& 0xf#32) :=
    (BitVec.ofNat_toNat (m := 32) (x := (w >>> 25) &&& 0xf#32)).trans (BitVec.setWidth_eq _)
  have hcompat :
      ((r.matchVal &&& (r.mask &&& 0x1E000000#32)) ==
        ((BitVec.ofNat 32 k.val <<< 25) &&& (r.mask &&& 0x1E000000#32))) = true := by
    rw [hbv, beq_iff_eq]
    exact op0_shift_compat w r.mask r.matchVal hmatch
  dsimp only at hk
  simp only [hcompat, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hk
  rw [hbv] at hk
  unfold CertiFFI.Grades.isFpSimdWord
  dsimp only
  rw [bit26_of_op0, low3_of_op0]
  exact hk

/-! ## 3. Listing-level CT1 static certificate (`CT1ListingSpec`) -/

/-- A statically verified listing whose every word is admitted by the narrow CT1 classifier. -/
structure CT1ListingSpec (t : Listing.Text) : Prop where
  valid : ∀ i, i < t.count → t.ValidAt i
  admissible : ∀ i, i < t.count → isAdmissibleCT1Word (t.words i) = true

/-- Check that every earlier rule in `l` is bitmask-disjoint from every later rule. -/
def pairwiseDisjoint : List ClassRule → Bool
  | [] => true
  | r :: rs => rs.all (fun r' => ruleDisjointFrom r r'.mask r'.matchVal) && pairwiseDisjoint rs

private theorem allClassRules_pairwiseDisjoint : pairwiseDisjoint allClassRules = true := by
  decide +kernel

private theorem find?_eq_of_pairwiseDisjoint {w : BitVec 32} :
    ∀ {l : List ClassRule} {idx : Nat} {r : ClassRule},
      pairwiseDisjoint l = true → l[idx]? = some r → r.matches w = true →
      l.find? (fun x : ClassRule => x.matches w) = some r
  | [], _, _, _, hget, _ => by simp at hget
  | r0 :: rs, 0, r, _, hget, hmatch => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [List.find?, hmatch]
  | r0 :: rs, idx + 1, r, hpd, hget, hmatch => by
    simp only [pairwiseDisjoint, Bool.and_eq_true] at hpd
    simp only [List.getElem?_cons_succ] at hget
    have hmem : r ∈ rs := List.mem_of_getElem? hget
    have hdisj := List.all_eq_true.mp hpd.1 r hmem
    simp only [ruleDisjointFrom, bne_iff_ne] at hdisj
    have hrm : (w &&& r.mask) = r.matchVal := by
      unfold ClassRule.matches at hmatch
      exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hmatch).1
    have hne : (w &&& r0.mask) ≠ r0.matchVal := fun h0 =>
      mask_disjoint hdisj w h0 hrm
    have h0false : r0.matches w = false := by
      unfold ClassRule.matches
      rw [beq_false_of_ne hne, Bool.false_and]
    simp only [List.find?, h0false]
    exact find?_eq_of_pairwiseDisjoint hpd.2 hget hmatch

/-- O(1) direct pattern-match lookup for all 89 classification rules. -/
def ruleAt : Nat → Option ClassRule
  | 0 => some ⟨.dit 1, 0xFFC00000#32, 0xA9400000#32, .ldpNoWb⟩
  | 1 => some ⟨.dit 2, 0x7F200000#32, 0x2A200000#32, .logicalShift⟩
  | 2 => some ⟨.dit 3, 0x7F200000#32, 0x0A200000#32, .logicalShift⟩
  | 3 => some ⟨.dit 4, 0x7F200000#32, 0x0A000000#32, .logicalShift⟩
  | 4 => some ⟨.dit 5, 0x7F200000#32, 0x2A000000#32, .logicalShift⟩
  | 5 => some ⟨.dit 6, 0x7F200000#32, 0x4B000000#32, .addSubShift⟩
  | 6 => some ⟨.dit 7, 0x7F200000#32, 0x0B000000#32, .addSubShift⟩
  | 7 => some ⟨.dit 8, 0xFFC00000#32, 0xD3400000#32, .none⟩
  | 8 => some ⟨.dit 9, 0x7FC00000#32, 0x29000000#32, .none⟩
  | 9 => some ⟨.dit 10, 0x7FC00000#32, 0x29800000#32, .stpWb⟩
  | 10 => some ⟨.dit 11, 0x7FC00000#32, 0x28800000#32, .stpWb⟩
  | 11 => some ⟨.dit 12, 0x7FC00000#32, 0x28C00000#32, .ldpWb⟩
  | 12 => some ⟨.dit 13, 0x7FC00000#32, 0x29C00000#32, .ldpWb⟩
  | 13 => some ⟨.dit 14, 0xFFC00000#32, 0x29400000#32, .ldpNoWb⟩
  | 14 => some ⟨.dit 15, 0x7F200000#32, 0x6B000000#32, .addSubShift⟩
  | 15 => some ⟨.dit 16, 0x7F800000#32, 0x11000000#32, .none⟩
  | 16 => some ⟨.dit 17, 0x7FE00000#32, 0x0B200000#32, .addExt⟩
  | 17 => some ⟨.dit 18, 0x7F800000#32, 0x31000000#32, .none⟩
  | 18 => some ⟨.dit 19, 0x7F200000#32, 0x2B000000#32, .addSubShift⟩
  | 19 => some ⟨.dit 20, 0x7F800000#32, 0x51000000#32, .none⟩
  | 20 => some ⟨.dit 21, 0x7F800000#32, 0x71000000#32, .none⟩
  | 21 => some ⟨.dit 22, 0x7FE0FC00#32, 0x1A000000#32, .none⟩
  | 22 => some ⟨.dit 23, 0x7FE0FC00#32, 0x3A000000#32, .none⟩
  | 23 => some ⟨.dit 24, 0x7FE0FC00#32, 0x5A000000#32, .none⟩
  | 24 => some ⟨.dit 25, 0x7FE0FC00#32, 0x7A000000#32, .none⟩
  | 25 => some ⟨.dit 26, 0x7FE08000#32, 0x1B000000#32, .none⟩
  | 26 => some ⟨.dit 27, 0xFFE0FC00#32, 0x9BC07C00#32, .none⟩
  | 27 => some ⟨.dit 28, 0xFF800000#32, 0x92000000#32, .logImm64⟩
  | 28 => some ⟨.dit 29, 0xFFC00000#32, 0x12000000#32, .logImm32⟩
  | 29 => some ⟨.dit 30, 0x7F200000#32, 0x6A000000#32, .logicalShift⟩
  | 30 => some ⟨.dit 31, 0xFF800000#32, 0xB2000000#32, .logImm64⟩
  | 31 => some ⟨.dit 32, 0xFFC00000#32, 0x32000000#32, .logImm32⟩
  | 32 => some ⟨.dit 33, 0xFF800000#32, 0xD2000000#32, .logImm64⟩
  | 33 => some ⟨.dit 34, 0xFFC00000#32, 0x52000000#32, .logImm32⟩
  | 34 => some ⟨.dit 35, 0x7F200000#32, 0x4A000000#32, .logicalShift⟩
  | 35 => some ⟨.dit 36, 0xFFE08000#32, 0x53000000#32, .none⟩
  | 36 => some ⟨.dit 37, 0xFFC00000#32, 0x93400000#32, .none⟩
  | 37 => some ⟨.dit 38, 0xFFE08000#32, 0x13000000#32, .none⟩
  | 38 => some ⟨.dit 39, 0xFFC00000#32, 0xB3400000#32, .none⟩
  | 39 => some ⟨.dit 40, 0xFFE08000#32, 0x33000000#32, .none⟩
  | 40 => some ⟨.dit 41, 0xFFE00000#32, 0x93C00000#32, .none⟩
  | 41 => some ⟨.dit 42, 0xFFE08000#32, 0x13800000#32, .none⟩
  | 42 => some ⟨.dit 43, 0xFFFFFC00#32, 0xDAC00C00#32, .none⟩
  | 43 => some ⟨.dit 44, 0xFFFFFC00#32, 0x5AC00800#32, .none⟩
  | 44 => some ⟨.dit 45, 0xFFFFFC00#32, 0xDAC00800#32, .none⟩
  | 45 => some ⟨.dit 46, 0x7FE0FC00#32, 0x1AC02000#32, .none⟩
  | 46 => some ⟨.dit 47, 0x7FE0FC00#32, 0x1AC02400#32, .none⟩
  | 47 => some ⟨.dit 48, 0x7FE0FC00#32, 0x1AC02C00#32, .none⟩
  | 48 => some ⟨.dit 49, 0x7FE00C00#32, 0x1A800000#32, .none⟩
  | 49 => some ⟨.dit 50, 0x7FE00C00#32, 0x1A800400#32, .none⟩
  | 50 => some ⟨.dit 51, 0x7FE00C00#32, 0x5A800000#32, .none⟩
  | 51 => some ⟨.dit 52, 0x7FE00C00#32, 0x5A800400#32, .none⟩
  | 52 => some ⟨.dit 53, 0xBFC00000#32, 0xB9400000#32, .none⟩
  | 53 => some ⟨.dit 54, 0xBFE00C00#32, 0xB8400C00#32, .singleWb⟩
  | 54 => some ⟨.dit 55, 0xBFE00C00#32, 0xB8400400#32, .singleWb⟩
  | 55 => some ⟨.dit 56, 0xFFC00000#32, 0x39400000#32, .none⟩
  | 56 => some ⟨.dit 57, 0xFFE00C00#32, 0x38400C00#32, .singleWb⟩
  | 57 => some ⟨.dit 58, 0xFFE00C00#32, 0x38400400#32, .singleWb⟩
  | 58 => some ⟨.dit 59, 0xBFE00C00#32, 0xB8400000#32, .none⟩
  | 59 => some ⟨.dit 60, 0xBFC00000#32, 0xB9000000#32, .none⟩
  | 60 => some ⟨.dit 61, 0xBFE00C00#32, 0xB8000C00#32, .singleWb⟩
  | 61 => some ⟨.dit 62, 0xBFE00C00#32, 0xB8000400#32, .singleWb⟩
  | 62 => some ⟨.dit 63, 0xFFC00000#32, 0x39000000#32, .none⟩
  | 63 => some ⟨.dit 64, 0xFFE00C00#32, 0x38000C00#32, .singleWb⟩
  | 64 => some ⟨.dit 65, 0xFFE00C00#32, 0x38000400#32, .singleWb⟩
  | 65 => some ⟨.dit 66, 0xBFE00C00#32, 0xB8000000#32, .none⟩
  | 66 => some ⟨.publicConst, 0xFF800000#32, 0xD2800000#32, .none⟩
  | 67 => some ⟨.publicConst, 0xFFC00000#32, 0x52800000#32, .none⟩
  | 68 => some ⟨.publicConst, 0xFF800000#32, 0x92800000#32, .none⟩
  | 69 => some ⟨.publicConst, 0xFFC00000#32, 0x12800000#32, .none⟩
  | 70 => some ⟨.publicConst, 0xFF800000#32, 0xF2800000#32, .none⟩
  | 71 => some ⟨.publicConst, 0xFFC00000#32, 0x72800000#32, .none⟩
  | 72 => some ⟨.publicAddr, 0x9F000000#32, 0x90000000#32, .none⟩
  | 73 => some ⟨.publicAddr, 0x9F000000#32, 0x10000000#32, .none⟩
  | 74 => some ⟨.control, 0xFC000000#32, (0x14#32 <<< 24), .none⟩
  | 75 => some ⟨.control, 0xFC000000#32, 0x94000000#32, .none⟩
  | 76 => some ⟨.control, 0xFF000010#32, 0x54000000#32, .none⟩
  | 77 => some ⟨.control, 0x7F000000#32, 0x34000000#32, .none⟩
  | 78 => some ⟨.control, 0x7F000000#32, 0x35000000#32, .none⟩
  | 79 => some ⟨.control, 0x7F000000#32, 0x36000000#32, .none⟩
  | 80 => some ⟨.control, 0x7F000000#32, 0x37000000#32, .none⟩
  | 81 => some ⟨.control, 0xFFFFFFFF#32, 0xD65F03C0#32, .none⟩
  | 82 => some ⟨.envelope, 0xFFFFFFE0#32, 0xD53B42A0#32, .none⟩
  | 83 => some ⟨.envelope, 0xFFFFFFE0#32, 0xD51B42A0#32, .none⟩
  | 84 => some ⟨.envelope, 0xFFFFFEFF#32, 0xD503405F#32, .none⟩
  | 85 => some ⟨.envelope, 0xFFFFFFE0#32, 0xD53B42C0#32, .none⟩
  | 86 => some ⟨.envelope, 0xFFFFFFE0#32, 0xD51B42C0#32, .none⟩
  | 87 => some ⟨.envelope, 0xFFFFFEFF#32, 0xD503403F#32, .none⟩
  | 88 => some ⟨.envelope, 0xFFFFFFFF#32, 0xD50330FF#32, .none⟩
  | _ => none

private theorem ruleAt_eq_getElem?_range :
    (List.range allClassRules.length).all (fun i => ruleAt i == allClassRules[i]?) = true := by
  decide +kernel

private theorem ruleAt_none_ge {idx : Nat} (h : allClassRules.length ≤ idx) :
    ruleAt idx = none := by
  have hlen : allClassRules.length = 89 := by decide +kernel
  rw [hlen] at h
  match idx, h with
  | n + 89, _ => rfl

private theorem ruleAt_eq_getElem? (idx : Nat) : ruleAt idx = allClassRules[idx]? := by
  by_cases h : idx < allClassRules.length
  · exact beq_iff_eq.mp (List.all_eq_true.mp ruleAt_eq_getElem?_range idx (List.mem_range.mpr h))
  · have hge : allClassRules.length ≤ idx := Nat.le_of_not_lt h
    rw [ruleAt_none_ge hge, List.getElem?_eq_none hge]

/-- O(1) indexed rule check: direct pattern-match lookup with zero list traversal in kernel. -/
def ruleMatchesAt (idx : Nat) (w : BitVec 32) : Bool :=
  match ruleAt idx with
  | some r => r.matches w
  | none => false

/-- Class assigned by rule `idx` (O(1) direct pattern-match lookup). -/
def ruleClassAt (idx : Nat) : Option CT1Class :=
  (ruleAt idx).map (·.cls)

/-- An O(1) indexed rule match determines `classifyWord w` uniquely (by pairwise disjointness). -/
theorem classifyWord_of_ruleMatchesAt {idx : Nat} {w : BitVec 32}
    (h : ruleMatchesAt idx w = true) :
    classifyWord w = ruleClassAt idx := by
  unfold ruleMatchesAt at h
  have hlink : ruleAt idx = allClassRules[idx]? := ruleAt_eq_getElem? idx
  cases hget : ruleAt idx with
  | none => simp [hget] at h
  | some r =>
    simp [hget] at h
    have hget' : allClassRules[idx]? = some r := hlink.symm.trans hget
    unfold classifyWord ruleClassAt
    rw [find?_eq_of_pairwiseDisjoint allClassRules_pairwiseDisjoint hget' h, hget]

/-- An O(1) indexed rule match implies `isAdmissibleCT1Word w = true`. -/
theorem isAdmissibleCT1Word_of_ruleMatchesAt {idx : Nat} {w : BitVec 32}
    (h : ruleMatchesAt idx w = true) :
    isAdmissibleCT1Word w = true := by
  have hc := classifyWord_of_ruleMatchesAt h
  unfold ruleMatchesAt at h
  cases hget : ruleAt idx with
  | none => simp [hget] at h
  | some r =>
    unfold isAdmissibleCT1Word
    rw [hc, ruleClassAt, hget]
    rfl

/-- Fast O(N) `CT1ListingSpec` constructor from a per-index `ValidAt` proof (e.g.
`(facts ·).toValidAt` from `walk_gen.render.render_facts`) and per-word rule indices `rIdx`. -/
theorem ct1ListingSpec_of_valid_and_ruleIndices {t : Listing.Text} {rIdx : Nat → Nat}
    (hv : ∀ i, i < t.count → t.ValidAt i)
    (hr : (List.range t.count).all (fun i => ruleMatchesAt (rIdx i) (t.words i)) = true) :
    CT1ListingSpec t :=
  ⟨hv, fun i hi => isAdmissibleCT1Word_of_ruleMatchesAt
    (List.all_eq_true.mp hr i (List.mem_range.mpr hi))⟩

/-- Fast O(N) `CT1ListingSpec` constructor using raw `t.check` and per-word rule indices `rIdx`. -/
theorem ct1ListingSpec_of_ruleIndices {t : Listing.Text} {rIdx : Nat → Nat}
    (hv : (List.range t.count).all t.check = true)
    (hr : (List.range t.count).all (fun i => ruleMatchesAt (rIdx i) (t.words i)) = true) :
    CT1ListingSpec t :=
  ct1ListingSpec_of_valid_and_ruleIndices (fun _ hi => Listing.Text.valid hv hi) hr

/-- Per-word class equality from the O(N) indexed rule check `hr`. -/
theorem classifyWord_eq_of_ruleIndices {t : Listing.Text} {rIdx : Nat → Nat}
    (hr : (List.range t.count).all (fun i => ruleMatchesAt (rIdx i) (t.words i)) = true)
    {i : Nat} (hi : i < t.count) :
    classifyWord (t.words i) = ruleClassAt (rIdx i) :=
  classifyWord_of_ruleMatchesAt (List.all_eq_true.mp hr i (List.mem_range.mpr hi))

/-- Build `CT1ListingSpec` from the two kernel-decided boolean checks emitted by `walk_gen`. -/
theorem ct1ListingSpec_of_checked {t : Listing.Text}
    (hv : (List.range t.count).all t.check = true)
    (ha : (List.range t.count).all (fun i => isAdmissibleCT1Word (t.words i)) = true) :
    CT1ListingSpec t :=
  ⟨fun _ hi => Listing.Text.valid hv hi,
   fun i hi => List.all_eq_true.mp ha i (List.mem_range.mpr hi)⟩

theorem CT1ListingSpec.classAt {t : Listing.Text} (h : CT1ListingSpec t)
    {i : Nat} (hi : i < t.count) : ∃ c, classifyWord (t.words i) = some c := by
  have ha := h.admissible i hi
  unfold isAdmissibleCT1Word at ha
  cases hc : classifyWord (t.words i) with
  | none => simp [hc] at ha
  | some c => exact ⟨c, rfl⟩

theorem CT1ListingSpec.noSveSme {t : Listing.Text} (h : CT1ListingSpec t)
    {i : Nat} (hi : i < t.count) : CertiFFI.Grades.isSveSmeWord (t.words i) = false := by
  obtain ⟨_, hc⟩ := h.classAt hi
  exact classifyWord_noSveSme hc

theorem CT1ListingSpec.noSveSmeV2 {t : Listing.Text} (h : CT1ListingSpec t)
    {i : Nat} (hi : i < t.count) : CertiFFI.Grades.isSveSmeWordV2 (t.words i) = false := by
  obtain ⟨_, hc⟩ := h.classAt hi
  exact classifyWord_noSveSmeV2 hc

theorem CT1ListingSpec.noFpSimd {t : Listing.Text} (h : CT1ListingSpec t)
    {i : Nat} (hi : i < t.count) : CertiFFI.Grades.isFpSimdWord (t.words i) = false := by
  obtain ⟨_, hc⟩ := h.classAt hi
  exact classifyWord_noFpSimd hc

theorem CT1ListingSpec.notDiv {t : Listing.Text} (h : CT1ListingSpec t)
    {i : Nat} (hi : i < t.count) : (t.words i &&& 0x7fe0f800#32) ≠ 0x1ac00800#32 := by
  obtain ⟨_, hc⟩ := h.classAt hi
  exact classifyWord_notDiv hc

theorem CT1ListingSpec.isDitWord {t : Listing.Text} (h : CT1ListingSpec t)
    {i : Nat} (hi : i < t.count) : CertiFFI.Grades.isDitWord (t.words i) = true := by
  obtain ⟨_, hc⟩ := h.classAt hi
  exact classifyWord_isDitWord hc

/-! ## 4. Per-form two-run dispatch from `Listing.Text` + `Text.ValidAt` -/

section CycleDecodeDispatch

variable {real : Type} [SailReal real] [SailReal.Laws real]
variable {pub : List Loc} {pubMem : Nat → Prop} {R I : State → Prop}

/-- `Op.addShift` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_add {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.AddSubShift.Fields} (hop : t.op i = .addShift x)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.AddSubShift.Add.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_add x hx hf hpc hI hR

/-- `Op.subShift` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_sub {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.AddSubShift.Fields} (hop : t.op i = .subShift x)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.AddSubShift.Sub.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_sub x hx hf hpc hI hR

/-- `Op.andShift` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_and {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.LogicalShift.And.Fields} (hop : t.op i = .andShift x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.LogicalShift.And.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_and x hx hf hpc hI hR

/-- `Op.bic` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_bic {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.LogicalShift.Bic.Fields} (hop : t.op i = .bic x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.LogicalShift.Bic.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_bic x hx hf hpc hI hR

/-- `Op.orn` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_orn {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.LogicalShift.Orn.Fields} (hop : t.op i = .orn x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.LogicalShift.Orn.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_orn x hx hf hpc hI hR

/-- `Op.orr` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_orr {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.LogicalShift.Orr.Fields} (hop : t.op i = .orr x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.LogicalShift.Orr.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_orr x hx hf hpc hI hR

/-- `Op.ubfm` at listing index `i` -> `SPairM` on `__DecodeExecute .__A64 (t.words i)`. -/
theorem listing_aluWord_ubfm {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.MaskImmediate.Fields} (hop : t.op i = .ubfm x)
    (hwf : Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (Impl.Forms.Bitfield.masks x).isSome = true)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hI : AluStepInv I x.Rd)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1) :
    SPairM IsaWitness.Std.Leak.eraseValue ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (t.words i))
      (__DecodeExecute (real := real) .__A64 (t.words i)) := by
  have hw : t.words i = Impl.Forms.Bitfield.Ubfm.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact aluWord_ubfm x hwf hm hf hpc hI hR

end CycleDecodeDispatch

/-- `Op.ldp` at listing index `i` -> `t.words i = LdpOffset.encode x` (feeding `ldpWord_spair`). -/
theorem listing_ldp_word {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.LoadStore.LdpOffset.Fields} (hop : t.op i = .ldp x) :
    t.words i = Impl.Forms.LoadStore.LdpOffset.encode x := by
  rw [← hv.encoded, hop]; rfl

/-- `Op.ret` at listing index `i` -> `t.words i = RET.data.encode x` (feeding `retWord_spairP`). -/
theorem listing_ret_word {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.Branch.RET.Fields} (hop : t.op i = .ret x) :
    t.words i = Impl.Forms.Branch.RET.data.encode x := by
  rw [← hv.encoded, hop]; rfl

/-- `Op.movz` (D2909 `publicConst`) at listing index `i` -> `TwoRunStepFullP` (`pub` kept). -/
theorem listing_movz_twoRunFull_pub [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
    (real : Type) [SailReal real] (pc : Int)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.MoveWide.Fields} (hop : t.op i = .movz x)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.MoveWide.Movz.form.seeIndex s.regs })
    (hsinvW : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t', cardInv s → UserReady Impl.Forms.MoveWide.Movz.form s →
      (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t' → cardInv t')
    (hready : ReadyPub pub (UserReady Impl.Forms.MoveWide.Movz.form)) :
    TwoRunStepFullP (fun s t' => UserReady Impl.Forms.MoveWide.Movz.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem cardInv := by
  have hw : t.words i = Impl.Forms.MoveWide.Movz.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw] at hcard_step ⊢
  exact TwoRunAluImm.movz_twoRunFull_pub hf hpc hocc hcard real pc hvl x hsinvSee hsinvW
    hcard_step hready

/-- `Op.adrp` (D2909 `publicAddr`) at listing index `i` -> `TwoRunStepFullP` (`pub` kept). -/
theorem listing_adrp_twoRunFull_pub [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
    (real : Type) [SailReal real] (pc : Int)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.AddressRelative.Adrp.Fields} (hop : t.op i = .adrp x)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs :=
        Register.SEE.set Impl.Forms.AddressRelative.Adrp.form.seeIndex s.regs })
    (hsinvW : ∀ v : BitVec 64, ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hcard_step : ∀ s t', cardInv s → UserReady Impl.Forms.AddressRelative.Adrp.form s →
      (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t' → cardInv t')
    (hready : ReadyPub pub (UserReady Impl.Forms.AddressRelative.Adrp.form)) :
    TwoRunStepFullP (fun s t' => UserReady Impl.Forms.AddressRelative.Adrp.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem cardInv := by
  have hw : t.words i = Impl.Forms.AddressRelative.Adrp.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw] at hcard_step ⊢
  exact TwoRunAluImm.adrp_twoRunFull_pub hf hpc hocc hcard real pc hvl x hsinvSee hsinvW
    hcard_step hready

/-- `Op.addImm` at listing index `i` -> `TwoRunStepFullP` (taint-dropping destination). -/
theorem listing_addImm_twoRunFull [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.AddSubImm.Fields} (hop : t.op i = .addImm x)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Add.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult false false x s.regs })
    (hcard_step : ∀ s t', cardInv s → UserReady Impl.Forms.AddSubImm.Add.form s →
      (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t' → cardInv t')
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Add.form)) :
    TwoRunStepFullP (fun s t' => UserReady Impl.Forms.AddSubImm.Add.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint false x)).pub pubMem
      cardInv := by
  have hw : t.words i = Impl.Forms.AddSubImm.Add.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw] at hcard_step ⊢
  exact TwoRunAluImm.addImm_twoRunFull hf hpc hocc hcard real pc x hsinvSee hsinvW
    hcard_step hready

/-- `Op.subImm` at listing index `i` -> `TwoRunStepFullP` (taint-dropping destination). -/
theorem listing_subImm_twoRunFull [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.AddSubImm.Fields} (hop : t.op i = .subImm x)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Sub.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult false true x s.regs })
    (hcard_step : ∀ s t', cardInv s → UserReady Impl.Forms.AddSubImm.Sub.form s →
      (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t' → cardInv t')
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Sub.form)) :
    TwoRunStepFullP (fun s t' => UserReady Impl.Forms.AddSubImm.Sub.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint false x)).pub pubMem
      cardInv := by
  have hw : t.words i = Impl.Forms.AddSubImm.Sub.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw] at hcard_step ⊢
  exact TwoRunAluImm.subImm_twoRunFull hf hpc hocc hcard real pc x hsinvSee hsinvW
    hcard_step hready

/-- `Op.subsImm` at listing index `i` -> `TwoRunStepFullP` (taint-dropping destination + flags). -/
theorem listing_subsImm_twoRunFull [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop} {sinv cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hocc : SInvOccIndep sinv)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ sinv s)
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Impl.Forms.AddSubImm.Fields} (hop : t.op i = .subsImm x)
    (hsinvSee : ∀ s : State, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubImm.Subs.form.seeIndex s.regs })
    (hsinvW : ∀ s : State, sinv s →
      sinv { s with regs := Impl.Forms.AddSubImm.writeResult true true x s.regs })
    (hcard_step : ∀ s t', cardInv s → UserReady Impl.Forms.AddSubImm.Subs.form s →
      (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t' → cardInv t')
    (hready : ReadyPub pub (UserReady Impl.Forms.AddSubImm.Subs.form)) :
    TwoRunStepFullP (fun s t' => UserReady Impl.Forms.AddSubImm.Subs.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem
      ((aluLab pub pubMem).drop (Impl.Forms.AddSubImm.resultFootprint true x)).pub pubMem
      cardInv := by
  have hw : t.words i = Impl.Forms.AddSubImm.Subs.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw] at hcard_step ⊢
  exact TwoRunAluImm.subsImm_twoRunFull hf hpc hocc hcard real pc x hsinvSee hsinvW
    hcard_step hready

/-- `Op.ldrU` at listing index `i` -> `TwoRunStepFullP` (public address base, `Rt` tainted). -/
theorem listing_ldrU_twoRunFull [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hundef : UndefPair gradeEraseValue (aluLab pub pubMem))
    (real : Type) [SailReal real] (pc : Int)
    (hread : MemReadPair gradeEraseValue (aluLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrImmU.data.calls (aluLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrImmU.form))
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.LoadStore.LdrImmU.Fields} (hop : t.op i = .ldrU x)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t' => UserReady Forms.LoadStore.LdrImmU.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => NoBti s.regs) := by
  have hw : t.words i = Forms.LoadStore.LdrImmU.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunLoad.ldrImmU_twoRunFull pub pubMem hf hpc hsys hundef real pc hread hcall hready
    x hRn

/-- `Op.ldrbU` at listing index `i` -> `TwoRunStepFullP` (public address base, `Rt` tainted). -/
theorem listing_ldrbU_twoRunFull [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem : Nat → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hundef : UndefPair gradeEraseValue (aluLab pub pubMem))
    (real : Type) [SailReal real] (pc : Int)
    (hread : MemReadPair gradeEraseValue (aluLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrbImmU.data.calls
      (aluLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrbImmU.form))
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.LoadStore.LdrbImmU.Fields} (hop : t.op i = .ldrbU x)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t' => UserReady Forms.LoadStore.LdrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => NoBti s.regs) := by
  have hw : t.words i = Forms.LoadStore.LdrbImmU.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunLoad.ldrbImmU_twoRunFull pub pubMem hf hpc hsys hundef real pc hread hcall hready
    x hRn

/-- `Op.strU` at listing index `i` -> `TwoRunStepFullP` (public address base, `pubMem'`). -/
theorem listing_strU_twoRunG [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem pubMem' : Nat → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hundef : UndefPair gradeEraseValue (gcsLab pub pubMem))
    (real : Type) [SailReal real] (pc : Int)
    (hwrite : MemWritePair gradeEraseValue (gcsLab pub pubMem) (gcsLab pub pubMem'))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrImmU.form))
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.LoadStore.StrImmU.Fields} (hop : t.op i = .strU x)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t' => UserReady Forms.LoadStore.StrImmU.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem' (fun s => GcsInv s.regs) := by
  have hw : t.words i = Forms.LoadStore.StrImmU.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunStore.strImmU_twoRunG pub pubMem pubMem' hf hpc hsys hundef real pc hwrite hcall
    hready x hRn

/-- `Op.strbU` at listing index `i` -> `TwoRunStepFullP` (public address base, `pubMem'`). -/
theorem listing_strbU_twoRunG [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {pub : List Loc} {pubMem pubMem' : Nat → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
    (hundef : UndefPair gradeEraseValue (gcsLab pub pubMem))
    (real : Type) [SailReal real] (pc : Int)
    (hwrite : MemWritePair gradeEraseValue (gcsLab pub pubMem) (gcsLab pub pubMem'))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrbImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrbImmU.form))
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.LoadStore.StrbImmU.Fields} (hop : t.op i = .strbU x)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t' => UserReady Forms.LoadStore.StrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem' (fun s => GcsInv s.regs) := by
  have hw : t.words i = Forms.LoadStore.StrbImmU.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunStore.strbImmU_twoRunG pub pubMem pubMem' hf hpc hsys hundef real pc hwrite hcall
    hready x hRn

/-- `Op.jump` (`B`) at listing index `i` -> `TwoRunStepFullP` (public control flow). -/
theorem listing_b_twoRunFull
    (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.B.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.B.form))
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : BitVec 26} (hop : t.op i = .jump x) :
    TwoRunStepFullP (fun s t' => UserReady Forms.Branch.B.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem (fun _ => True) := by
  have hw : t.words i = Forms.Branch.B.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunBranch.b_twoRunFull pub pubMem hf hpc hvl hR hcall hundef hready real x pc

/-- `Op.bl` (`BL`) at listing index `i` -> `TwoRunStepFullP` (public call). -/
theorem listing_bl_twoRunFull
    (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.BL.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.BL.form))
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : BitVec 26} (hop : t.op i = .bl x) :
    TwoRunStepFullP (fun s t' => UserReady Forms.Branch.BL.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem (fun _ => True) := by
  have hw : t.words i = Forms.Branch.BL.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunBranch.bl_twoRunFull pub pubMem hf hpc hvl hR hcall hundef hready real x pc

/-- `Op.condBranch` (`B.cond`) at listing index `i` -> `TwoRunStepFullP` (public flags). -/
theorem listing_bcond_twoRunFull
    (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.BCond.data.calls
      ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.BCond.form))
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.Branch.BCond.Fields} (hop : t.op i = .condBranch x) :
    TwoRunStepFullP (fun s t' => UserReady Forms.Branch.BCond.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem (fun _ => True) := by
  have hw : t.words i = Forms.Branch.BCond.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunBranch.bcond_twoRunFull pub pubMem hf hpc hvl hR hcall hundef hready real x pc

/-- `Op.cbz` at listing index `i` -> `TwoRunStepFullP` (public operand). -/
theorem listing_cbz_twoRunFull
    (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.CBZ.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBZ.form))
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.Branch.CBZ.Fields} (hop : t.op i = .cbz x) :
    TwoRunStepFullP (fun s t' => UserReady Forms.Branch.CBZ.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem (fun _ => True) := by
  have hw : t.words i = Forms.Branch.CBZ.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunBranch.cbz_twoRunFull pub pubMem hf hpc hvl hR hcall hundef hready real x pc

/-- `Op.cbnz` at listing index `i` -> `TwoRunStepFullP` (public operand). -/
theorem listing_cbnz_twoRunFull
    (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.CBNZ.data.calls
      ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.CBNZ.form))
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.Branch.CBNZ.Fields} (hop : t.op i = .cbnz x) :
    TwoRunStepFullP (fun s t' => UserReady Forms.Branch.CBNZ.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem (fun _ => True) := by
  have hw : t.words i = Forms.Branch.CBNZ.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunBranch.cbnz_twoRunFull pub pubMem hf hpc hvl hR hcall hundef hready real x pc

/-- `Op.ret` at listing index `i` -> `TwoRunStepFullP` (public link register). -/
theorem listing_ret_twoRunFull
    (pub : List Loc) (pubMem : Nat → Prop)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false) (hR : ∀ l ∈ Forms.Branch.RET.data.reads, l ∈ pub)
    (hcall : CallsPair gradeEraseValue Forms.Branch.RET.data.calls ⟨pub, pubMem, fun _ => True⟩)
    (hundef : UndefPair gradeEraseValue ⟨pub, pubMem, fun _ => True⟩)
    (hready : ReadyPub pub (UserReady Forms.Branch.RET.form))
    (real : Type) [SailReal real] (pc : Int)
    {t : Listing.Text} {i : Nat} (hv : t.ValidAt i)
    {x : Forms.Branch.RET.Fields} (hop : t.op i = .ret x) :
    TwoRunStepFullP (fun s t' => UserReady Forms.Branch.RET.form s ∧
        (__DecodeA64 (real := real) pc (t.words i) : SailM Unit) s = .ok () t')
      pub pubMem pub pubMem (fun _ => True) := by
  have hw : t.words i = Forms.Branch.RET.data.encode x := by
    rw [← hv.encoded, hop]; rfl
  rw [hw]
  exact TwoRunBranch.ret_twoRunFull pub pubMem hf hpc hvl hR hcall hundef hready real x pc

/-- Per-form two-run availability tag: identifies which CertiFFI two-run rule family backs each
`Listing.Op` (for static audit and generator dispatch). -/
inductive TwoRunRuleFamily where
  | cycleAluWord       -- `CT0AluCard.aluWord_*` (`SPairM` on `__DecodeExecute`)
  | cycleLdpWord       -- `CT0LdpWord.ldpWord_spair` (`SPairM` on `__DecodeExecute`)
  | cycleRetWord       -- `RetWord.ret_decodeExecute_spair_offSRP` (`SPairM` on `__DecodeExecute`)
  | gradesAluImm       -- `TwoRunAluImm.*_twoRunFull` / `_pub`
  | gradesBranch       -- `TwoRunBranch.*_twoRunFull`
  | gradesLoadU        -- `TwoRunLoad.*_twoRunFull`
  | gradesStoreU       -- `TwoRunStore.*_twoRunG`
  | ditEnvelope        -- `TwoRun.Dit.step` / `Envelope`
  | publicFormFallback -- `TwoRunBranch.publicForm_twoRunFull` (when operands are public)
  | nonDitForm         -- excluded from narrow CT1 DIT window (rejected by `classifyWord`)
  deriving DecidableEq, Repr

/-- Map each `Listing.Op` to its backing CertiFFI two-run rule family. -/
def opRuleFamily : Listing.Op → TwoRunRuleFamily
  | .addShift _ | .subShift _ | .andShift _ | .bic _ | .orn _ | .orr _ | .ubfm _ => .cycleAluWord
  | .ldp _ => .cycleLdpWord
  | .ret _ => .cycleRetWord
  | .addImm _ | .subImm _ | .subsImm _ | .movz _ | .adrp _ => .gradesAluImm
  | .jump _ | .bl _ | .condBranch _ | .cbz _ | .cbnz _ => .gradesBranch
  | .ldrU _ | .ldrbU _ => .gradesLoadU
  | .strU _ | .strbU _ => .gradesStoreU
  | .mrs _ => .ditEnvelope
  | .ldrhU _ | .strhU _ | .ldrReg _ | .ldrbReg _ | .strbReg _ | .andsImm _ => .nonDitForm
  | .plain _
  | .ldpV _ | .ldpVPost _ | .stpV _ | .ldrVPost _ | .strVPost _ | .strVReg _ | .vec _ => .nonDitForm
  | _ => .publicFormFallback

/-! ## 5. `CT0` / `CT0V` composition bridges and DIT preservation -/

/-- Constant-label CT0 + CT1 listing certificate from a single `StepPair` and `Lockstep`. -/
theorem ct1_and_ct0_of_stepPair {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S : SLab} {t : Listing.Text}
    (hct1 : CT1ListingSpec t)
    (hlock : Lockstep real inv S)
    (hst : StepPair er (UserCycle real inv) S S) :
    CT1ListingSpec t ∧ CT0Claim real inv er S :=
  ⟨hct1, ct0_of_stepPair hlock hst⟩

/-- Indexed CT0V + CT1 listing certificate from per-index `StepPair`s and `LockstepV`. -/
theorem ct1_and_ct0V_of_stepPairs {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {N : Nat} {t : Listing.Text}
    (hct1 : CT1ListingSpec t)
    (hlock : LockstepV real inv L N)
    (hst : ∀ i, i < N → StepPair er (UserCycle real inv) (L i) (L (i + 1))) :
    CT1ListingSpec t ∧ CT0ClaimV real inv er L N :=
  ⟨hct1, ct0V_of_stepPairs hlock hst⟩

/-- Indexed CT0V + CT1 listing certificate via `ct0V_chain` (discharging cycle prologue/poll). -/
theorem ct1_and_ct0V_chain
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {L L₀ : Nat → SLab} {N : Nat} {t : Listing.Text}
    (hct1 : CT1ListingSpec t)
    (hle : ∀ i, i < N → (L₀ i).Le (L (i + 1)))
    (hoff : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.Off s)
    (hq : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ i, i < N → ∀ s, (L₀ i).sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ i, i < N → ∀ s, (L₀ i).sinv s → BttNotReset s.regs)
    (hagreeP : ∀ i, i < N → ∀ s s' : State, SLow (L₀ i) s s' →
      Agree IsaWitness.ModelIface.Step.TwoRun.pollLocs s.regs s'.regs)
    (hsinvT : ∀ i, i < N → ∀ s t : State, (L₀ i).sinv s → t.regs = s.regs → t.mem = s.mem →
      (L₀ i).sinv t)
    (hlock : LockstepV real inv L N)
    (hsee : ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s'))
    (hns : ∀ i, i < N → ∀ s, (L₀ i).sinv s → ∀ (b : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) s ≠
        .error (.User (.Error_SError b)) r)
    (hbody : ∀ i, i < N → SPairM er (L₀ i) (L₀ i) (L (i + 1)) Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT1ListingSpec t ∧ CT0ClaimV real inv er L N :=
  ⟨hct1, ct0V_chain hle hoff hq htme hbtt hagreeP hsinvT hlock hsee hns hbody⟩

export IsaWitness.Release.TwoRun.Dit (alu_inv ret_inv)

/-! ## 6. Non-vacuity witness -/

private def sampleWords : Nat → BitVec 32
  | 0 => 0x8B020020#32 -- ADD X0, X1, X2 (DIT row 7)
  | 1 => 0xD2800023#32 -- MOVZ X3, #1 (publicConst)
  | _ => 0xD65F03C0#32 -- RET X30 (control)

private def sampleOps : Nat → Listing.Op
  | 0 => .addShift ⟨1, 0, 2, 0, 1, 0⟩
  | 1 => .movz ⟨1, 0, 1, 3⟩
  | _ => .ret ⟨30⟩

private def sampleFlows : Nat → Flow Int
  | 0 => .next 1
  | 1 => .next 2
  | _ => .indirect 30

private def sampleText : Listing.Text :=
  ⟨0x1000#64, 3, sampleWords, sampleOps, sampleFlows⟩

private theorem sample_checked :
    (List.range sampleText.count).all sampleText.check = true := by
  decide +kernel

private theorem sample_admissible :
    (List.range sampleText.count).all
      (fun i => isAdmissibleCT1Word (sampleText.words i)) = true := by
  decide +kernel

/-- Non-vacuity witness: a concrete 3-word listing spanning `dit`, `publicConst`, and `control`
satisfies `CT1ListingSpec`, yields exact per-word `CT1Class` values, and is non-SVE/SME/div. -/
theorem twoRunTable_nonvacuous :
    ∃ t : Listing.Text,
      t.count = 3 ∧
      CT1ListingSpec t ∧
      classifyWord (t.words 0) = some (.dit 7) ∧
      classifyWord (t.words 1) = some .publicConst ∧
      classifyWord (t.words 2) = some .control ∧
      (∀ i < t.count, CertiFFI.Grades.isSveSmeWord (t.words i) = false) ∧
      (∀ i < t.count, CertiFFI.Grades.isDitWord (t.words i) = true) := by
  have hspec : CT1ListingSpec sampleText :=
    ct1ListingSpec_of_checked sample_checked sample_admissible
  refine ⟨sampleText, rfl, hspec, ?_, ?_, ?_,
    fun i hi => hspec.noSveSme hi, fun i hi => hspec.isDitWord hi⟩ <;>
    decide +kernel


/-- Kernel-checked negative witnesses: bogus PSTATE op2=5, reserved MSR DIT/SSBS #2, non-X30 RET,
UNDEF 32-bit MoveWide hw>=2, UNDEF/CU sub-encodings, and SME V2 FMOPA are all rejected. -/
theorem twoRunTable_rejects_undef_and_bogus :
    classifyWord 0xD50341BF#32 = none ∧
    classifyWord 0xD503425F#32 = none ∧
    classifyWord 0xD503423F#32 = none ∧
    classifyWord 0xD65F0000#32 = none ∧
    classifyWord 0x52C00000#32 = none ∧
    classifyWord 0x12C00000#32 = none ∧
    classifyWord 0x72C00000#32 = none ∧
    classifyWord 0x8BC10000#32 = none ∧
    classifyWord 0x2A018000#32 = none ∧
    classifyWord 0x8B211400#32 = none ∧
    classifyWord 0x9200FC00#32 = none ∧
    classifyWord 0xA9400020#32 = none ∧
    classifyWord 0xA8C10821#32 = none ∧
    classifyWord 0xA9BF0821#32 = none ∧
    classifyWord 0xF8408421#32 = none ∧
    classifyWord 0x80800000#32 = none := by
  decide +kernel

end CertiFFI.Card.Walk.TwoRunTable
end
