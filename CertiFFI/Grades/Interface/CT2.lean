/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.CT1

/-!
# CT2.R0 – CT2.R4 Architectural Residue Ladder (D1640, Approved Ladder, [F])

Cumulative architectural residue grades reusing CT0's relation (`ofLocs pub pubMem`):
- `CT2_R0`: GPRs secret-independent at return (callee-saved restored; `x8/16/17/18`
  NOT excluded; declared secret return regs excluded).
- `CT2_R1`: `R0` + NZCV.
- `CT2_R2`: `R1` + every byte written during the run outside declared output
  regions is secret-independent at return or restored to entry value.
- `CT2_R3`: `R2` + V0-V31 (low 128 bits) + FPSR if FP/SIMD is on path.
- `CT2_R4`: `R3` + full SVE width (Z/P/FFR), or proved no SVE/SME on path.
Microarchitectural residue belongs to CT-T and is never claimed here.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- Declared ABI return/callee-saved policy for CT2 residue checks. -/
structure ResidueABI where
  calleeSaved : List Loc
  pubArgRegs : List Loc
  declSecretOutRegs : List Loc
  declSecretOutMem : Nat → Prop

/-- All architectural GPR locations whose return value must be secret-independent
    (all GPRs except `declSecretOutRegs`; `x8, x16, x17, x18` are NOT excluded). -/
def residueGprCheck (abi : ResidueABI) (allGprs : List Loc) : List Loc :=
  allGprs.filter fun l => decide (l ∉ abi.declSecretOutRegs)

/-- Physical byte `pa` was written during a run with observation trace `obs`. -/
def writtenPA (obs : TraceObs) (pa : Nat) : Prop :=
  ∃ c ∈ obs, ∃ e ∈ c.2, ∃ base n va k val tag,
    e = .memWrite base n va k val tag ∧ base ≤ pa ∧ pa < base + n

/-- **CT2.R0 (GPR Residue)**. -/
def CT2_R0 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI) (allGprs : List Loc) : Prop :=
  CT0Full step pub pubMem inv halted ∧
  (∀ n s t obs, inv s → RunToHalt step halted n s t obs →
    Agree abi.calleeSaved s.regs t.regs) ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
    Agree (residueGprCheck abi allGprs) t₁.regs t₂.regs)

/-- **CT2.R1 (R0 + NZCV Residue)**. -/
def CT2_R1 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI) (allGprs nzcvLocs : List Loc) : Prop :=
  CT2_R0 step pub pubMem inv halted abi allGprs ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
    Agree nzcvLocs t₁.regs t₂.regs)

/-- **CT2.R2 (R1 + Written Memory Residue)**. -/
def CT2_R2 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI) (allGprs nzcvLocs : List Loc) : Prop :=
  CT2_R1 step pub pubMem inv halted abi allGprs nzcvLocs ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
    ∀ pa, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ abi.declSecretOutMem pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa))

/-- **CT2.R3 (R2 + FP/SIMD Residue)**. -/
def CT2_R3 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI)
    (allGprs nzcvLocs fpSimdLocs : List Loc) (usesFpSimd : Prop) : Prop :=
  CT2_R2 step pub pubMem inv halted abi allGprs nzcvLocs ∧
  (usesFpSimd →
    ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
      Agree fpSimdLocs t₁.regs t₂.regs)

/-- **CT2.R4 (R3 + Full SVE Width or No-SVE/SME)**. -/
def CT2_R4 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop) (abi : ResidueABI)
    (allGprs nzcvLocs fpSimdLocs sveLocs : List Loc)
    (usesFpSimd noSveSmeOnPath : Prop) : Prop :=
  CT2_R3 step pub pubMem inv halted abi allGprs nzcvLocs fpSimdLocs usesFpSimd ∧
  (noSveSmeOnPath ∨
    ∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
      RunToHalt step halted n₁ s₁ t₁ obs₁ → RunToHalt step halted n₂ s₂ t₂ obs₂ →
      Agree sveLocs t₁.regs t₂.regs)


/-! ## HIGH-A / HIGH-C / MED-2 Fix Addition: Pinned `CT2_R0_Spec`..`CT2_R4_Spec`

`CT2_R0`..`CT2_R4` above are DEPRECATED (free location lists, free flags, and
deprecated `CT0Full`). The `CT2_R*_Spec` ladder below:
* builds on `CT0Return step pub pubMem inv retPC` (HIGH-A);
* fixes all architectural register sets as concrete `def`s (`allGprLocs`,
  `calleeSavedLocs`, `nzcvLocs`, `fpSimdLocs`, `sveSmeLocs`) (HIGH-C);
* computes `runUsesFpSimd` and `runNoSveSme` from the run's fetched words in
  `img` (HIGH-C);
* handles all three spec exceptions cleanly (MED-2):
  (i) `calleeSavedLocs` equal entry AND are excluded from secret-independence
      (so a caller's secret in callee-saved regs does not falsely fail R0);
  (ii) `pubArgRegs` are checked secret-independent;
  (iii) `unchangedOutRegs` (e.g. `x1` returned unchanged) equal entry.
-/

/-- All 31 architectural GPRs (`x0..x30`) plus `SP_EL0`. -/
def allGprLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ [.field .SP_EL0]

/-- AAPCS64 callee-saved registers: `x19..x28`, `x29` (FP), `x30` (LR), `SP_EL0`. -/
def calleeSavedLocs : List Loc :=
  ((List.finRange 31).filter (fun i => 19 ≤ i.val)).map Loc.gpr ++ [.field .SP_EL0]

/-- Architectural NZCV condition flags. -/
def nzcvLocs : List Loc := [.nzcv]

/-- Architectural FP/AdvSIMD state: `V0..V31` (low 128 bits of `Z0..Z31`), `FPSR`, `FPCR`. -/
def fpSimdLocs : List Loc :=
  (List.finRange 32).map Loc.vlow ++ [.field .FPSR, .field .FPCR]

/-- Architectural SVE/SME state: `Z0..Z31`, `P0..P15`, `FFR`, `ZA`, `ZT0`. -/
def sveSmeLocs : List Loc :=
  (List.finRange 32).map Loc.z ++ (List.finRange 16).map Loc.p ++
  [.field ._FFR, .field ._ZA, .field ._ZT0]

/-- Minimal ABI exception declaration (callee-saved list is FIXED by AAPCS64,
    never caller-chosen). -/
structure ResiduePolicy where
  /-- Public input argument registers (spec exception ii). -/
  pubArgRegs : List Loc
  /-- Registers declared returned unchanged from entry, e.g. `x1` (spec iii). -/
  unchangedOutRegs : List Loc
  /-- Registers declared to carry secret output (excluded from scrub). -/
  declSecretOutRegs : List Loc
  /-- Physical addresses declared to carry secret output memory. -/
  declSecretOutMem : Nat → Prop

/-- GPRs subject to secret-independence at return: all 31 GPRs + SP minus
    callee-saved (which must equal entry), unchanged outputs (equal entry), and
    declared secret outputs. -/
def residueGprSpec (pol : ResiduePolicy) : List Loc :=
  allGprLocs.filter (fun l =>
    l ∉ calleeSavedLocs ∧ l ∉ pol.unchangedOutRegs ∧ l ∉ pol.declSecretOutRegs)

/-- Computed from the run: some executed instruction in `obs` is FP/AdvSIMD. -/
def runUsesFpSimd (img : List (BitVec 64 × BitVec 32)) (obs : TraceObs) : Prop :=
  ∃ c ∈ obs, ∃ w, lookupWord img c.1 = some w ∧ isFpSimdWord w = true

/-- Computed from the run: every executed instruction in `obs` is non-SVE/SME. -/
def runNoSveSme (img : List (BitVec 64 × BitVec 32)) (obs : TraceObs) : Prop :=
  ∀ c ∈ obs, ∃ w, lookupWord img c.1 = some w ∧ isSveSmeWord w = false

/-- **Canonical CT2.R0** (GPR residue, HIGH-A/C + MED-2 closed). -/
def CT2_R0_Spec (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) (pol : ResiduePolicy) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT0Return step pub pubMem inv retPC ∧
  (∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    Agree calleeSavedLocs s.regs t.regs ∧
    Agree pol.unchangedOutRegs s.regs t.regs) ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
    Agree (residueGprSpec pol ++ pol.pubArgRegs) t₁.regs t₂.regs)

/-- **Canonical CT2.R1** (R0 + NZCV condition flags). -/
def CT2_R1_Spec (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) (pol : ResiduePolicy) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R0_Spec step pub pubMem inv retPC pol ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
    Agree nzcvLocs t₁.regs t₂.regs)

/-- **Canonical CT2.R2** (R1 + written-memory scrub/restore). -/
def CT2_R2_Spec (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) (pol : ResiduePolicy) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R1_Spec step pub pubMem inv retPC pol ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
    ∀ pa : Nat, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ pol.declSecretOutMem pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa))

/-- **Canonical CT2.R3** (R2 + FP/SIMD scrub whenever run executes FP/SIMD). -/
def CT2_R3_Spec (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) (pol : ResiduePolicy) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R2_Spec step pub pubMem inv retPC pol ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
    (runUsesFpSimd img obs₁ ∨ runUsesFpSimd img obs₂) →
    Agree fpSimdLocs t₁.regs t₂.regs)

/-- **Canonical CT2.R4** (R3 + proved no-SVE/SME from fetched words OR all
    SVE/SME registers secret-independent at return). -/
def CT2_R4_Spec (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) (pol : ResiduePolicy) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R3_Spec img step pub pubMem inv retPC pol ∧
  ((∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      runNoSveSme img obs) ∨
   (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq π s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      Agree sveSmeLocs t₁.regs t₂.regs))


/-! ## HIGH-E / HIGH-F / MED-5 Addition: Finite `MemRegion`, Constrained
    `ResiduePolicy.WellFormed`, & Canonical `CT2_R0_G`..`CT2_R4_G` -/

/-- Finite physical memory region `[base, base + size)` for declared secret
    outputs (MED-5: rules out `declSecretOutMem := True`). -/
structure MemRegion where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Membership in a finite list of declared `MemRegion`s. -/
def inMemRegions (rs : List MemRegion) (pa : Nat) : Prop :=
  ∃ r ∈ rs, r.base ≤ pa ∧ pa < r.base + r.size

/-- AAPCS64 return + indirect result registers (`x0..x8`). -/
def abiReturnRegLocs : List Loc :=
  ((List.finRange 31).filter (fun i => i.val ≤ 8)).map Loc.gpr

/-- AAPCS64 argument registers (`x0..x7`). -/
def abiArgRegLocs : List Loc :=
  ((List.finRange 31).filter (fun i => i.val ≤ 7)).map Loc.gpr

/-- **MED-5**: `ResiduePolicy` is well-formed w.r.t. finite `outRegions`:
    * `declSecretOutRegs ⊆ x0..x8` (cannot empty R0 with `allGprLocs`);
    * `unchangedOutRegs ⊆ x0..x7`;
    * `declSecretOutMem` equals the finite union `inMemRegions outRegions`
      (cannot empty R2 with `True`). -/
def ResiduePolicy.WellFormed (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  (∀ l ∈ pol.declSecretOutRegs, l ∈ abiReturnRegLocs) ∧
  (∀ l ∈ pol.unchangedOutRegs, l ∈ abiArgRegLocs) ∧
  (∀ pa : Nat, pol.declSecretOutMem pa ↔ inMemRegions outRegions pa)

/-- Run-computed no-SVE/SME using `isSveSmeWordV2` (covers SME FMOPA). -/
def runNoSveSmeV2 (img : List (BitVec 64 × BitVec 32)) (obs : TraceObs) : Prop :=
  ∀ c ∈ obs, ∃ w, lookupWord img c.1 = some w ∧ isSveSmeWordV2 w = false

/-- **Canonical CT2.R0 (HIGH-E/F + MED-2/5 closed)**. -/
def CT2_R0_G (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0G step pub pubMem inv retPC ∧
  ImageBound img pubMem inv step retPC ∧
  ResiduePolicy.WellFormed pol outRegions ∧
  CT2_R0_Spec step pub pubMem inv retPC pol

/-- **Canonical CT2.R1**. -/
def CT2_R1_G (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT2_R0_G img step pub pubMem inv retPC pol outRegions ∧
  CT2_R1_Spec step pub pubMem inv retPC pol

/-- **Canonical CT2.R2**. -/
def CT2_R2_G (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT2_R1_G img step pub pubMem inv retPC pol outRegions ∧
  CT2_R2_Spec step pub pubMem inv retPC pol

/-- **Canonical CT2.R3** (FP/SIMD check over `ImageBound` `img`). -/
def CT2_R3_G (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT2_R2_G img step pub pubMem inv retPC pol outRegions ∧
  CT2_R3_Spec img step pub pubMem inv retPC pol

/-- **Canonical CT2.R4** (SVE/SME check using `isSveSmeWordV2` over `ImageBound`). -/
def CT2_R4_G (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R3_G img step pub pubMem inv retPC pol outRegions ∧
  ((∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      runNoSveSmeV2 img obs) ∨
   (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq π s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      Agree sveSmeLocs t₁.regs t₂.regs))


/-! ## MED-12 Addition: Bounded `MemRegion` Cap (`ResiduePolicy.WellFormedV2`) -/

/-- Maximum total bytes allowed across declared secret output `MemRegion`s
    (1 MiB; refutes Plant P19 `[0, 2^64)` unbounded-region escape). -/
def maxDeclSecretMemBytes : Nat := 1048576

/-- Total byte size of a finite list of `MemRegion`s. -/
def totalMemRegionBytes (rs : List MemRegion) : Nat :=
  rs.foldl (fun acc r => acc + r.size) 0

/-- **MED-12**: well-formed `ResiduePolicy` with bounded total output region
    size (`totalMemRegionBytes outRegions ≤ maxDeclSecretMemBytes`). -/
def ResiduePolicy.WellFormedV2 (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  ResiduePolicy.WellFormed pol outRegions ∧
  totalMemRegionBytes outRegions ≤ maxDeclSecretMemBytes

/-- **Canonical CT2.R0..R4 V2** (uses `CT0V2` and bounded `WellFormedV2`). -/
def CT2_R0_V2 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0V2 step pub pubMem inv retPC ∧
  ImageBound img pubMem inv step retPC ∧
  ResiduePolicy.WellFormedV2 pol outRegions ∧
  CT2_R0_Spec step pub pubMem inv retPC pol

def CT2_R4_V2 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64)
    (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R0_V2 img step pub pubMem inv retPC pol outRegions ∧
  CT2_R3_Spec img step pub pubMem inv retPC pol ∧
  ((∀ n s t obs, inv s → RunToHalt step (ReturnTo retPC) n s t obs →
      runNoSveSmeV2 img obs) ∨
   (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq π s₁ s₂ →
      RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
      Agree sveSmeLocs t₁.regs t₂.regs))


/-! ## HIGH-N / LOW-10 (V3) Addition: Complete `CT2_R0_V3`..`CT2_R4_V3` Ladder
    (ABI `ReturnFrom`, NO `retPC`) -/

/-- **Canonical CT2.R0 V3** (GPR residue, ABI `ReturnFrom`, bounded `WellFormedV2`). -/
def CT2_R0_V3 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT0V3 step pub pubMem inv ∧
  ImageBoundV3 img pubMem inv step ∧
  ResiduePolicy.WellFormedV2 pol outRegions ∧
  (∀ n s t obs, inv s → RunToHalt step (ReturnFrom s) n s t obs →
    Agree calleeSavedLocs s.regs t.regs ∧
    Agree pol.unchangedOutRegs s.regs t.regs) ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂ →
    Agree (residueGprSpec pol ++ pol.pubArgRegs) t₁.regs t₂.regs)

/-- **Canonical CT2.R1 V3** (R0 + NZCV). -/
def CT2_R1_V3 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R0_V3 img step pub pubMem inv pol outRegions ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂ →
    Agree nzcvLocs t₁.regs t₂.regs)

/-- **Canonical CT2.R2 V3** (R1 + written-memory scrub/restore). -/
def CT2_R2_V3 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R1_V3 img step pub pubMem inv pol outRegions ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂ →
    ∀ pa : Nat, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ pol.declSecretOutMem pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa))

/-- **Canonical CT2.R3 V3** (R2 + FP/SIMD scrub when run executes FP/SIMD). -/
def CT2_R3_V3 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R2_V3 img step pub pubMem inv pol outRegions ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂ →
    (runUsesFpSimd img obs₁ ∨ runUsesFpSimd img obs₂) →
    Agree fpSimdLocs t₁.regs t₂.regs)

/-- **Canonical CT2.R4 V3** (R3 + proved no-SVE/SME OR SVE/SME scrubbed). -/
def CT2_R4_V3 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R3_V3 img step pub pubMem inv pol outRegions ∧
  ((∀ n s t obs, inv s → RunToHalt step (ReturnFrom s) n s t obs →
      runNoSveSmeV2 img obs) ∨
   (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq π s₁ s₂ →
      RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁ →
      RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂ →
      Agree sveSmeLocs t₁.regs t₂.regs))


/-! ## HIGH-P (V4) Addition: Complete `CT2_R0_V4`..`CT2_R4_V4` Ladder on `CT0V4` -/

def CT2_R0_V4 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT0V4 img step pub pubMem inv ∧
  ImageBoundV3 img pubMem inv step ∧
  ResiduePolicy.WellFormedV2 pol outRegions ∧
  (∀ n s t obs, inv s → RunToReturn step img s n s t obs →
    Agree calleeSavedLocs s.regs t.regs ∧
    Agree pol.unchangedOutRegs s.regs t.regs) ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToReturn step img s₁ n₁ s₁ t₁ obs₁ →
    RunToReturn step img s₂ n₂ s₂ t₂ obs₂ →
    Agree (residueGprSpec pol ++ pol.pubArgRegs) t₁.regs t₂.regs)

def CT2_R1_V4 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R0_V4 img step pub pubMem inv pol outRegions ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToReturn step img s₁ n₁ s₁ t₁ obs₁ →
    RunToReturn step img s₂ n₂ s₂ t₂ obs₂ →
    Agree nzcvLocs t₁.regs t₂.regs)

def CT2_R2_V4 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R1_V4 img step pub pubMem inv pol outRegions ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToReturn step img s₁ n₁ s₁ t₁ obs₁ →
    RunToReturn step img s₂ n₂ s₂ t₂ obs₂ →
    ∀ pa : Nat, (writtenPA obs₁ pa ∨ writtenPA obs₂ pa) → ¬ pol.declSecretOutMem pa →
      t₁.mem.get? pa = t₂.mem.get? pa ∨
      (t₁.mem.get? pa = s₁.mem.get? pa ∧ t₂.mem.get? pa = s₂.mem.get? pa))

def CT2_R3_V4 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R2_V4 img step pub pubMem inv pol outRegions ∧
  (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToReturn step img s₁ n₁ s₁ t₁ obs₁ →
    RunToReturn step img s₂ n₂ s₂ t₂ obs₂ →
    (runUsesFpSimd img obs₁ ∨ runUsesFpSimd img obs₂) →
    Agree fpSimdLocs t₁.regs t₂.regs)

def CT2_R4_V4 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  CT2_R3_V4 img step pub pubMem inv pol outRegions ∧
  ((∀ n s t obs, inv s → RunToReturn step img s n s t obs →
      runNoSveSmeV2 img obs) ∨
   (∀ n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂,
      inv s₁ → inv s₂ → LowEq π s₁ s₂ →
      RunToReturn step img s₁ n₁ s₁ t₁ obs₁ →
      RunToReturn step img s₂ n₂ s₂ t₂ obs₂ →
      Agree sveSmeLocs t₁.regs t₂.regs))


/-! ## HIGH-Q (V5) Addition: Complete `CT2_R0_V5`..`CT2_R4_V5` (`∀-liveness`) -/

def CT2_R0_V5 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0V5 img step pub pubMem inv ∧
  CT2_R0_V4 img step pub pubMem inv pol outRegions

def CT2_R1_V5 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0V5 img step pub pubMem inv ∧
  CT2_R1_V4 img step pub pubMem inv pol outRegions

def CT2_R2_V5 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0V5 img step pub pubMem inv ∧
  CT2_R2_V4 img step pub pubMem inv pol outRegions

def CT2_R3_V5 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0V5 img step pub pubMem inv ∧
  CT2_R3_V4 img step pub pubMem inv pol outRegions

def CT2_R4_V5 (img : List (BitVec 64 × BitVec 32))
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (pol : ResiduePolicy) (outRegions : List MemRegion) : Prop :=
  CT0V5 img step pub pubMem inv ∧
  CT2_R4_V4 img step pub pubMem inv pol outRegions

end CertiFFI.Grades
