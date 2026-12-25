/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.Config

/-!
# CT1 Data-Independent Timing Interface (D1640, Approved Ladder + G5, [F])

Follows `security-grades-approved.md`:
- CT0Full + `cfg.dit = true` (FEAT_DIT);
- inside the DIT window (`inWindow k`): `PSTATE.DIT = 1` (`ditActive`) and
  instruction word is DIT-listed or public control (`ditOrPubCtrl`);
- on every step: no SVE/SME (`noSveSme`);
- outside the DIT window (`¬ inWindow k`, G5): no secret-dependent operand
  (`noSecretOperandOutside`);
- P3 (Arm's DIT timing contract) is a named `CLAIM_CONDITION` in the ledger,
  never a Lean hypothesis.
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- **CT1 (Data-Independent Timing, Approved Ladder + G5)**. -/
def CT1 (cfg : GradeConfig) (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop)
    (inWindow : Nat → Prop) (ditActive : State → Prop)
    (fetchedAt : State → BitVec 32 → Prop)
    (ditOrPubCtrl noSveSme : BitVec 32 → Prop)
    (noSecretOperandOutside : State → BitVec 32 → Prop) : Prop :=
  cfg.dit = true ∧
  CT0Full step pub pubMem inv halted ∧
  ∀ (n k : Nat) (s s_k t : State) (obs obs_k : TraceObs) (w : BitVec 32),
    inv s → RunToHalt step halted n s t obs →
    k < n → RunN step k s s_k obs_k →
    fetchedAt s_k w →
    noSveSme w ∧
    (inWindow k → ditActive s_k ∧ ditOrPubCtrl w) ∧
    (¬ inWindow k → noSecretOperandOutside s_k w)


/-! ## HIGH-A / HIGH-B / MED-3 Fix Addition: Pinned `CT1Spec`

`CT1` above is DEPRECATED (free predicates & `CT0Full`). `CT1Spec` below fixes
every architectural predicate as a concrete `def`:
* `GradeConfig.Admissible cfg` and `cfg.dit = true` (MED-3);
* `CT0Return step pub pubMem inv retPC` (HIGH-A, stops at return);
* `ditActiveConcrete`: concrete `s.regs.PSTATE.DIT = 1#1` (HIGH-B);
* `lookupWord`: deterministic word lookup in pinned code image `img`;
* `isSveSmeWord`, `isFpSimdWord`, `isDitWord`: pinned AArch64 encoding
  classifiers (no caller-chosen `Prop`s);
* Window `win : PCWindow` is a public PC range `[lo, hi)`.
-/

/-- Public PC range `[lo, hi)` bounding the DIT-protected secret window. -/
abbrev PCWindow := BitVec 64 × BitVec 64

/-- Concrete window membership predicate on public PC. -/
def inPCWindow (win : PCWindow) (s : State) : Prop :=
  win.1.toNat ≤ s.regs._PC.toNat ∧ s.regs._PC.toNat < win.2.toNat

/-- Concrete architectural `PSTATE.DIT = 1` check. -/
def ditActiveConcrete (s : State) : Prop :=
  s.regs.PSTATE.DIT = 1#1

/-- Deterministic lookup of the 32-bit instruction word at `pc` in a pinned
    code image `img`. -/
def lookupWord : List (BitVec 64 × BitVec 32) → BitVec 64 → Option (BitVec 32)
  | [], _ => none
  | (a, w) :: rest, pc => if a == pc then some w else lookupWord rest pc

/-- Pinned AArch64 encoding classifier for SVE/SME instructions:
    SVE occupies `op0 = 0b0010` (`bits[28:25] == 0x2`); SME `SMSTART`/`SMSTOP`
    sit in `MSR SVCR` (`0xd503407f` mask `0xfffff0ff`). -/
def isSveSmeWord (w : BitVec 32) : Bool :=
  (((w >>> 25) &&& 0xf#32) == 0x2#32) ||
  ((w &&& 0xfffff0ff#32) == 0xd503407f#32)

/-- Pinned AArch64 encoding classifier for FP / AdvSIMD instructions:
    Data Processing SIMD/FP (`bits[28:25] ∈ {0x7, 0xf}`) and FP/SIMD loads &
    stores (`bits[27:25] ∈ {0x4, 0x6}` with `bit[26] = 1`). -/
def isFpSimdWord (w : BitVec 32) : Bool :=
  let op0 := (w >>> 25) &&& 0xf#32
  (op0 == 0x7#32) || (op0 == 0xf#32) ||
  (((w >>> 26) &&& 0x1#32) == 0x1#32 &&
   (((w >>> 25) &&& 0x7#32) == 0x4#32 || ((w >>> 25) &&& 0x7#32) == 0x6#32))

/-- The instruction groups that may run in a DIT window, as pairs (mask, value).
    Data processing: the general-purpose instructions on Arm's list of
    data-independent-time instructions (DDI 0487 N.a, C5.2.4), and `ADR`, `ADRP`,
    `MOVZ`, `MOVN`, which read no register. All other data processing is refused:
    `UDIV`, `SDIV`, `PACGA`, `SUBP`, `SUBPS`, `IRG`, `GMI`, `PAC*`, `AUT*`, `ADDG`,
    `SUBG`, `ADDPT`, `SUBPT`, `MADDPT`, `MSUBPT`.

    Loads and stores other than those of `swapGroups` are accepted as a class, also some
    that Arm does not list (LDR literal, LDRAA, LDRAB, PRFM, CPY/SET, STG/LDG, LD64B/ST64B,
    RCW and GCS). Branches and exception instructions are accepted as a class, too: also
    branches that check a pointer signature (`BRAA`, `RETAA` and others), and `SVC`, `HVC`,
    `SMC`, `BRK`, `HLT` and others. CT0 covers their addresses and targets, not a time that
    depends on the data that they move. The system instructions in the last group are
    restricted again by `isDitWord` and `isDitWordV2`. -/
def ditGroups : List (BitVec 32 × BitVec 32) :=
  [(0x1f000000#32, 0x10000000#32), -- ADR, ADRP (no register input)
   (0x1f800000#32, 0x11000000#32), -- ADD, ADDS, SUB, SUBS (immediate)
   (0x7ff00000#32, 0x11c00000#32), -- SMAX, UMAX, SMIN, UMIN (immediate)
   (0x1f800000#32, 0x12000000#32), -- AND, ORR, EOR, ANDS (immediate)
   (0x1f800000#32, 0x12800000#32), -- MOVN, MOVZ, MOVK
   (0x1f800000#32, 0x13000000#32), -- SBFM, BFM, UBFM
   (0x7fa00000#32, 0x13800000#32), -- EXTR
   (0x1f000000#32, 0x0a000000#32), -- logical (shifted register)
   (0x1f200000#32, 0x0b000000#32), -- ADD, ADDS, SUB, SUBS (shifted register)
   (0x1fe00000#32, 0x0b200000#32), -- ADD, ADDS, SUB, SUBS (extended register)
   (0x1fe0fc00#32, 0x1a000000#32), -- ADC, ADCS, SBC, SBCS
   (0xffe07c10#32, 0xba000400#32), -- RMIF
   (0xffffbc1f#32, 0x3a00080d#32), -- SETF8, SETF16
   (0x3fe00410#32, 0x3a400000#32), -- CCMN, CCMP
   (0x3fe00800#32, 0x1a800000#32), -- CSEL, CSINC, CSINV, CSNEG
   (0x7fffe000#32, 0x5ac00000#32), -- RBIT, REV16, REV32, REV, CLZ, CLS, CTZ, CNT
   (0x7ffffc00#32, 0x5ac02000#32), -- ABS
   (0x7fe0f000#32, 0x1ac02000#32), -- LSLV, LSRV, ASRV, RORV
   (0x7fe0e000#32, 0x1ac04000#32), -- CRC32
   (0x7fe0f000#32, 0x1ac06000#32), -- SMAX, UMAX, SMIN, UMIN (register)
   (0x7fe00000#32, 0x1b000000#32), -- MADD, MSUB
   (0xff600000#32, 0x9b200000#32), -- SMADDL, SMSUBL, UMADDL, UMSUBL
   (0xff608000#32, 0x9b400000#32), -- SMULH, UMULH
   (0x0a000000#32, 0x08000000#32), -- loads and stores
   (0x1c000000#32, (0x14#32 <<< 24))] -- branches, exceptions, system

/-- `CAS`, `CASP`, `SWP` and the unprivileged `CAST`, `CASPT`, `SWPT`, all sizes and
    orderings, as pairs (mask, value). They access memory, but Arm does not list them as
    data-independent-time instructions. -/
def swapGroups : List (BitVec 32 × BitVec 32) :=
  [(0x3fa07c00#32, 0x08a07c00#32), -- CAS, CASB, CASH; A, L, AL
   (0xbfa07c00#32, 0x08207c00#32), -- CASP; A, L, AL
   (0x3f20fc00#32, 0x38208000#32), -- SWP, SWPB, SWPH; A, L, AL
   (0x7fa07c00#32, 0x49807c00#32), -- CAST, CASPT; A, L, AL
   (0xbf20fc00#32, 0x19208400#32)] -- SWPT; A, L, AL

/-- `w` is one of the instructions of `swapGroups`. -/
def isSwapWord (w : BitVec 32) : Bool :=
  swapGroups.any fun g => (w &&& g.1) == g.2

/-- `w` lies in one of the groups of `ditGroups` and in none of `swapGroups`. -/
def inDitGroup (w : BitVec 32) : Bool :=
  (ditGroups.any fun g => (w &&& g.1) == g.2) && !isSwapWord w

/-- The system instructions that `isDitWord` accepts, as pairs (mask, value). `NOP`, `SB`,
    `CSDB`, `CFINV`, and the accesses to `DIT` and `SSBS` that the table of generated
    proofs contains. Arm's instruction pages mark only `CFINV` of these as
    data-independent-time. Nothing here checks that a register written to `DIT` or `SSBS`
    is public. -/
def sysGroups : List (BitVec 32 × BitVec 32) :=
  [(0xffffffff#32, 0xd503201f#32), -- NOP
   (0xffffffff#32, 0xd50330ff#32), -- SB
   (0xffffffff#32, 0xd503229f#32), -- CSDB
   (0xffffffff#32, 0xd500401f#32), -- CFINV
   (0xfffff0ff#32, 0xd503405f#32), -- MSR DIT, #imm
   (0xfffffeff#32, 0xd503403f#32), -- MSR SSBS, #0 or #1
   (0xffffffe0#32, 0xd53b42a0#32), -- MRS Xt, DIT
   (0xffffffe0#32, 0xd51b42a0#32), -- MSR DIT, Xt
   (0xffffffe0#32, 0xd53b42c0#32), -- MRS Xt, SSBS
   (0xffffffe0#32, 0xd51b42c0#32)] -- MSR SSBS, Xt

/-- `w` is one of the instructions of `sysGroups`. -/
def isAllowedSysWord (w : BitVec 32) : Bool :=
  sysGroups.any fun g => (w &&& g.1) == g.2

/-- DIT word classifier: a word of `ditGroups` that is not SVE or SME, not in
    `swapGroups`, and, if it is a system instruction (`0xd5000000` mask `0xff800000`),
    in `sysGroups`. So it refuses `AXFLAG`, `XAFLAG`, and `MRS` and `MSR` with any system
    register other than `DIT` and `SSBS`. -/
def isDitWord (w : BitVec 32) : Bool :=
  if isSveSmeWord w then false
  else if (w &&& 0xff800000#32) == 0xd5000000#32 && !isAllowedSysWord w then false
  else inDitGroup w

/-- **Canonical CT1 (DIT-Window Constant-Time, HIGH-A/B + MED-3 closed)**:
    Only `cfg`, `img`, `win`, `step`, `pub`, `pubMem`, `inv`, and `retPC` are
    parameters; all DIT/decoder/operand checks are pinned definitions.

    CT1 asks for DIT = 1 at every instruction in the window and does not ask for it outside.
    Arm's promise (DDI 0487 M.c and N.a, B1.5.6) covers a secret in a register only
    if the instruction that produced it, and every instruction that uses it, is
    data-independent-time and runs in the same stretch with DIT = 1, and if it is never used
    to form an address. So it does not cover a secret that the caller computed into a
    register before DIT was set, nor one that is used after DIT is cleared. The caller
    should set DIT before it first touches the secret, use only data-independent-time
    instructions on it, and keep DIT set until the last use; the callee must not clear it. A
    secret loaded from ordinary memory inside the stretch meets the condition on the
    producer, but Arm warns that the time may still depend on a memory value that was also
    accessed outside the stretch, so passing it in memory is not a full substitute. -/
def CT1Spec
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  GradeConfig.Admissible cfg ∧
  cfg.dit = true ∧
  CT0Return step pub pubMem inv retPC ∧
  (∀ (k : Nat) (s m : State) (obs : TraceObs),
    inv s → RunNBeforeHalt step (ReturnTo retPC) k s m obs → ¬ ReturnTo retPC m →
    ∃ w : BitVec 32,
      lookupWord img m.regs._PC = some w ∧
      isSveSmeWord w = false ∧
      (inPCWindow win m → ditActiveConcrete m ∧ isDitWord w = true) ∧
      (¬ inPCWindow win m →
        ∀ m₂ t₁ t₂ : State, inv m₂ → LowEq π m m₂ → step m t₁ → step m₂ t₂ →
          Agree pub t₁.regs t₂.regs))


/-! ## HIGH-E / HIGH-F / HIGH-G / MED-7 Addition: `ImageBound`, `isSveSmeWordV2`,
    `isDitWordV2`, `insnOperandLocs`, & Canonical `CT1G` -/

/-- **HIGH-F (`ImageBound`)**: ties the code image `img` to physical memory
    `s.mem` and to every executed PC / `AK_ifetch` event along any
    `RunNBeforeHalt` prefix (ruling out `img := []` and fake images). -/
def ImageBound (img : List (BitVec 64 × BitVec 32)) (pubMem : Nat → Prop)
    (inv : State → Prop) (step : StepRel) (retPC : BitVec 64) : Prop :=
  (∀ p ∈ img,
    pubMem p.1.toNat ∧ pubMem (p.1.toNat + 1) ∧
    pubMem (p.1.toNat + 2) ∧ pubMem (p.1.toNat + 3) ∧
    ∀ s : State, inv s → readWord32 s.mem p.1.toNat = some p.2) ∧
  (∀ (n : Nat) (s m : State) (obs : TraceObs),
    inv s → RunNBeforeHalt step (ReturnTo retPC) n s m obs →
    (¬ ReturnTo retPC m → ∃ w, lookupWord img m.regs._PC = some w ∧
      readWord32 m.mem m.regs._PC.toNat = some w) ∧
    (∀ c ∈ obs, ∃ w, lookupWord img c.1 = some w) ∧
    (∀ c ∈ obs, ∀ e ∈ c.2, ∀ pa sz va tg,
      e = .memRead pa sz va (.AK_ifetch ()) tg →
      ∃ w, lookupWord img (BitVec.ofNat 64 pa) = some w))

/-- **HIGH-I (Plant P15 closed)**: SVE (`op0 = 0b0010`), SME data-processing
    (`bit[31] = 1, op0 = 0b0000`, e.g. `FMOPA 0x80800000`), and SME
    `SMSTART`/`SMSTOP` (`MSR SVCR`). -/
def isSveSmeWordV2 (w : BitVec 32) : Bool :=
  let op0 := (w >>> 25) &&& 0xf#32
  (op0 == 0x2#32) ||
  (((w >>> 31) == 1#32) && (op0 == 0x0#32)) ||
  ((w &&& 0xfffff0ff#32) == 0xd503407f#32)

/-- **MED-7**: tightened DIT classifier: a word of `ditGroups` that is not SVE or
    SME, not in `swapGroups`, and not a system instruction (`0xd5000000` mask
    `0xff800000`, with the pair forms `MRRS`, `MSRR`, `SYSP`), except `NOP`, `SB`, `CSDB`
    and `MSR DIT, #imm`. So it refuses `CFINV`, which Arm lists, and the other accesses to
    `DIT` and `SSBS` that `isDitWord` accepts: stricter. -/
def isDitWordV2 (w : BitVec 32) : Bool :=
  if isSveSmeWordV2 w then false
  else
    let isSys := (w &&& 0xff800000#32) == 0xd5000000#32
    let isAllowedSys :=
      w == 0xd503201f#32 || w == 0xd50330ff#32 || w == 0xd503229f#32 ||
      (w &&& 0xfffff0ff#32) == 0xd503405f#32
    if isSys && !isAllowedSys then false else inDitGroup w

/-- Helper: convert 5-bit register index to `Option Loc` (`31` = ZR/SP). -/
def gprLocOf5 (r : Nat) : List Loc :=
  if h : r < 31 then [.gpr ⟨r, h⟩] else []

/-- **HIGH-G**: concrete source-operand register `Loc`s decoded from an AArch64
    32-bit instruction word (`Rn = bits[9:5]`, `Rm = bits[20:16]`,
    `Ra = bits[14:10]`, plus `nzcv`). -/
def insnOperandLocs (w : BitVec 32) : List Loc :=
  let rn := ((w >>> 5) &&& 0x1f#32).toNat
  let rm := ((w >>> 16) &&& 0x1f#32).toNat
  let ra := ((w >>> 10) &&& 0x1f#32).toNat
  let op0 := (w >>> 25) &&& 0xf#32
  if op0 == 0x5#32 || op0 == 0xd#32 then
    gprLocOf5 rn ++ gprLocOf5 rm ++ gprLocOf5 ra ++ [.nzcv]
  else if op0 == 0x8#32 || op0 == 0x9#32 then
    gprLocOf5 rn ++ [.nzcv]
  else
    gprLocOf5 rn ++ gprLocOf5 rm

/-- **Canonical CT1G (HIGH-E/F/G + MED-3/7 closed)**:
    Requires `GradeConfig.Admissible cfg`, `cfg.dit = true`, `CT0G` (including
    `InvAdmissible`), `ImageBound` (tying `img` to `s.mem` & fetches), and
    two-run G5 over ACTUAL reached pairs `(m₁, m₂)` at step `k` from valid
    low-equivalent entries `(s₁, s₂)`.
    Limits of Arm's promise on time: see `CT1Spec`. -/
def CT1G
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  GradeConfig.Admissible cfg ∧
  cfg.dit = true ∧
  CT0G step pub pubMem inv retPC ∧
  ImageBound img pubMem inv step retPC ∧
  (∀ (k : Nat) (s₁ s₂ m₁ m₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnTo retPC) k s₁ m₁ obs₁ →
    RunNBeforeHalt step (ReturnTo retPC) k s₂ m₂ obs₂ →
    ¬ ReturnTo retPC m₁ →
    ∃ w : BitVec 32,
      lookupWord img m₁.regs._PC = some w ∧
      isSveSmeWordV2 w = false ∧
      (inPCWindow win m₁ → ditActiveConcrete m₁ ∧ isDitWordV2 w = true) ∧
      (¬ inPCWindow win m₁ → Agree (insnOperandLocs w) m₁.regs m₂.regs))


/-! ## HIGH-M / LOW-7 Addition: FP/SIMD/SVE Operand Decoding (`insnOperandLocsV2`)
    & Canonical `CT1V2`

* **HIGH-M (Plant P18 closed)**: `insnOperandLocsV2` decodes FP/AdvSIMD (`vlow`
  + `FPCR`/`FPSR`) and SVE/SME (`z` + `p` + `FFR`) source operands for
  FP/SIMD/SVE instructions (e.g. `FMUL d0, d1, d2` `0x1e620820`), so secret FP
  operands outside the DIT window fail G5. Store data register `Rt` is excluded
  under the spec's "load/store data latency excluded" rule.
* **LOW-7 (`ImageBound`)**: `readWord32 m.mem m.regs._PC.toNat` assumes
  identity-mapped code VA=PA; for translated EL0, the `AK_ifetch` PA clause
  binds physical fetch addresses to `img`.
-/

/-- Helper: convert 5-bit SIMD/FP register index (`0..31`) to `Loc.vlow`. -/
def vlowLocOf5 (r : Nat) : List Loc :=
  if h : r < 32 then [.vlow ⟨r, h⟩] else []

/-- Helper: convert 5-bit SVE register index (`0..31`) to `Loc.z`. -/
def zLocOf5 (r : Nat) : List Loc :=
  if h : r < 32 then [.z ⟨r, h⟩] else []

/-- **HIGH-M**: concrete source-operand `Loc`s including GPRs, `nzcv`,
    FP/AdvSIMD (`vlow`, `FPCR`, `FPSR`), and SVE (`z`, `FFR`).
    Note: store data register `Rt` is excluded per "load/store data latency
    excluded". -/
def insnOperandLocsV2 (w : BitVec 32) : List Loc :=
  let rn := ((w >>> 5) &&& 0x1f#32).toNat
  let rm := ((w >>> 16) &&& 0x1f#32).toNat
  let ra := ((w >>> 10) &&& 0x1f#32).toNat
  if isSveSmeWordV2 w then
    zLocOf5 rn ++ zLocOf5 rm ++ zLocOf5 ra ++ [.field ._FFR]
  else if isFpSimdWord w then
    vlowLocOf5 rn ++ vlowLocOf5 rm ++ vlowLocOf5 ra ++ [.field .FPCR, .field .FPSR]
  else
    insnOperandLocs w

/-- **Canonical CT1V2 (HIGH-M + MED-13 closed)**: uses `CT0V2`, `ImageBound`,
    and `insnOperandLocsV2` (covering FP/SIMD/SVE operands outside the window).
    Limits of Arm's promise on time: see `CT1Spec`. -/
def CT1V2
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  GradeConfig.Admissible cfg ∧
  cfg.dit = true ∧
  CT0V2 step pub pubMem inv retPC ∧
  ImageBound img pubMem inv step retPC ∧
  (∀ (k : Nat) (s₁ s₂ m₁ m₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnTo retPC) k s₁ m₁ obs₁ →
    RunNBeforeHalt step (ReturnTo retPC) k s₂ m₂ obs₂ →
    ¬ ReturnTo retPC m₁ →
    ∃ w : BitVec 32,
      lookupWord img m₁.regs._PC = some w ∧
      isSveSmeWordV2 w = false ∧
      (inPCWindow win m₁ → ditActiveConcrete m₁ ∧ isDitWordV2 w = true) ∧
      (¬ inPCWindow win m₁ → Agree (insnOperandLocsV2 w) m₁.regs m₂.regs))


/-! ## HIGH-N / MED-14 (V3) Addition: `ImageBoundV3`, `insnOperandLocsV3`, `CT1V3` -/

/-- **HIGH-N + HIGH-F (`ImageBoundV3`)**: ties `img` to `s.mem` and every
    executed PC / `AK_ifetch` PA along `RunNBeforeHalt step (ReturnFrom s)`
    (no caller-chosen `retPC`). -/
def ImageBoundV3 (img : List (BitVec 64 × BitVec 32)) (pubMem : Nat → Prop)
    (inv : State → Prop) (step : StepRel) : Prop :=
  (∀ p ∈ img,
    pubMem p.1.toNat ∧ pubMem (p.1.toNat + 1) ∧
    pubMem (p.1.toNat + 2) ∧ pubMem (p.1.toNat + 3) ∧
    ∀ s : State, inv s → readWord32 s.mem p.1.toNat = some p.2) ∧
  (∀ (n : Nat) (s m : State) (obs : TraceObs),
    inv s → RunNBeforeHalt step (ReturnFrom s) n s m obs →
    (¬ ReturnFrom s m → ∃ w, lookupWord img m.regs._PC = some w ∧
      readWord32 m.mem m.regs._PC.toNat = some w) ∧
    (∀ c ∈ obs, ∃ w, lookupWord img c.1 = some w) ∧
    (∀ c ∈ obs, ∀ e ∈ c.2, ∀ pa sz va tg,
      e = .memRead pa sz va (.AK_ifetch ()) tg →
      ∃ w, lookupWord img (BitVec.ofNat 64 pa) = some w))

/-- **MED-14**: FP/SIMD load/store base GPR (`Rn`/`Rm`/`SP_EL0`) and
    `FMOV`-from-GPR source `Rn` decoded as GPRs in addition to `vlow`/`z`. -/
def isFpSimdLdSt (w : BitVec 32) : Bool :=
  (((w >>> 26) &&& 0x1#32) == 0x1#32) &&
  (((w >>> 25) &&& 0x7#32) == 0x4#32 || ((w >>> 25) &&& 0x7#32) == 0x6#32)

def isFmovFromGpr (w : BitVec 32) : Bool :=
  (w &&& 0x5f3ffc00#32) == 0x1e270000#32

/-- ORR (shifted register) reads only Rn and Rm. Register 31 is ZR in both fields.
Bits 15:10 specify the shift amount. The 32-bit form disallows shifts of 32 or more. -/
def isOrrShiftedReg (w : BitVec 32) : Bool :=
  (w &&& 0x7f200000#32) == 0x2a000000#32 &&
    ((w &&& 0x80000000#32) != 0#32 || (w &&& 0x8000#32) == 0#32)

def insnOperandLocsV3 (w : BitVec 32) : List Loc :=
  let rn := ((w >>> 5) &&& 0x1f#32).toNat
  let rm := ((w >>> 16) &&& 0x1f#32).toNat
  if isOrrShiftedReg w then
    gprLocOf5 rn ++ gprLocOf5 rm
  else if isFpSimdLdSt w then
    gprLocOf5 rn ++ gprLocOf5 rm ++ [.field .SP_EL0] ++ insnOperandLocsV2 w
  else if isFmovFromGpr w then
    gprLocOf5 rn ++ insnOperandLocsV2 w
  else
    insnOperandLocsV2 w

/-- **Canonical CT1V3 (HIGH-N + MED-14 closed, NO `retPC`)**.
    Limits of Arm's promise on time: see `CT1Spec`. -/
def CT1V3
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  GradeConfig.Admissible cfg ∧
  cfg.dit = true ∧
  CT0V3 step pub pubMem inv ∧
  ImageBoundV3 img pubMem inv step ∧
  (∀ (k : Nat) (s₁ s₂ m₁ m₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnFrom s₁) k s₁ m₁ obs₁ →
    RunNBeforeHalt step (ReturnFrom s₂) k s₂ m₂ obs₂ →
    ¬ ReturnFrom s₁ m₁ →
    ∃ w : BitVec 32,
      lookupWord img m₁.regs._PC = some w ∧
      isSveSmeWordV2 w = false ∧
      (inPCWindow win m₁ → ditActiveConcrete m₁ ∧ isDitWordV2 w = true) ∧
      (¬ inPCWindow win m₁ → Agree (insnOperandLocsV3 w) m₁.regs m₂.regs))


/-! ## HIGH-P (V4) Addition: Canonical `CT1V4` (Built on `CT0V4`) -/

/-- **Canonical CT1V4 (HIGH-P closed)**.
    Limits of Arm's promise on time: see `CT1Spec`. -/
def CT1V4
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  GradeConfig.Admissible cfg ∧
  cfg.dit = true ∧
  CT0V4 img step pub pubMem inv ∧
  ImageBoundV3 img pubMem inv step ∧
  (∀ (k : Nat) (s₁ s₂ m₁ m₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnFrom s₁) k s₁ m₁ obs₁ →
    RunNBeforeHalt step (ReturnFrom s₂) k s₂ m₂ obs₂ →
    ¬ ReturnFrom s₁ m₁ →
    ∃ w : BitVec 32,
      lookupWord img m₁.regs._PC = some w ∧
      isSveSmeWordV2 w = false ∧
      (inPCWindow win m₁ → ditActiveConcrete m₁ ∧ isDitWordV2 w = true) ∧
      (¬ inPCWindow win m₁ → Agree (insnOperandLocsV3 w) m₁.regs m₂.regs))


/-! ## HIGH-Q (V5) Addition: Canonical `CT1V5` (`∀-liveness` via `CT0V5`) -/

/-- **CT1V5**: `CT0V5` and `CT1V4`.
    Limits of Arm's promise on time: see `CT1Spec`. -/
def CT1V5
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop :=
  CT0V5 img step pub pubMem inv ∧
  CT1V4 cfg img win step pub pubMem inv

end CertiFFI.Grades
