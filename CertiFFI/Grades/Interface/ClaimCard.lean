/- SPDX-License-Identifier: Apache-2.0 -/
/- DRAFT DEFINITIONS. DO NOT BUILD A CLAIM ON THEM.
   Some of these definitions differ from the text of our security-grades standard (v2),
   others share a gap with that text. We found this by reading, not by a proof in Lean.
   Some can hold for code that does not have the property.
   No claim that README.md or docs/MATRIX.md names uses this file. Other modules here do.
   "Canonical", "closed" and "valid release claim" below refer to earlier reviews, not to a finished definition.
   Known gaps in this file, perhaps not all: the card has no field for the kind of evidence, nor for a grade that failed or was not tried; on `ProtoClaimCardV2`, CT0 and CT-S0 cannot both hold, because SSBS is not public there. -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Interface.Model
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.CT1
public import CertiFFI.Grades.Interface.CT2
public import CertiFFI.Grades.Interface.Speculative
public import CertiFFI.Grades.Interface.Fault

/-!
# Canonical Model-Cycle `StepRel` & Release `ClaimCard` (D1640, MED-S)

Closes Reviewer-2 `MED-S` and all `MED-inherent` claim-binding items:
1. `modelCycleStep`: the canonical Sail AArch64 fetch-decode-execute cycle
   relation (`IsaWitness.ModelIface.Model.__TopLevel`), zero `ArmFull` opens.
2. `ClaimCard`: auditable release claim-card structure fixing `step :=
   modelCycleStep real`, recording the L2 chip `GradeConfig` + admissibility
   proof + L2 export name, the cited functional-spec theorem name + `refState`,
   and the ABI-bound `pub`/`pubMem`/`pol`/`outRegions`/`outLocs`/`outMem`
   printed by the release gate.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.ModelIface.Model
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- **Canonical architectural cycle step relation (MED-S)**:
    the Sail AArch64 fetch-decode-execute cycle `__TopLevel ()`. Every release
    grade claim (`ClaimCard.Holds*`) fixes `step := modelCycleStep real`. -/
def modelCycleStep (real : Type) [SailReal real] : StepRel :=
  fun s t => (__TopLevel (real := real) () : SailM Unit) s = .ok () t

/-- **Release Claim Card (MED-S + MED-inherent)**:
    Packages every target-specific parameter of a V4 security/fault grade claim
    so the release gate can audit and print the L2 chip config source, ABI
    public/secret signature, output regions, and cited functional spec theorem,
    while fixing `step := modelCycleStep real`. -/
structure ClaimCard where
  /-- Target binary / function identifier. -/
  targetName : String
  /-- SHA-256 of the pinned ELF / binary artifact. -/
  binarySha256 : String
  /-- Entry PC of the target function. -/
  entryPC : BitVec 64
  /-- Pinned reachable code closure image. -/
  img : CodeImage
  /-- L2 chip hardware configuration (e.g. `gb10GradeConfig`). -/
  cfg : GradeConfig
  /-- L1 admissibility proof for `cfg`. -/
  cfgAdmissible : GradeConfig.Admissible cfg
  /-- Fully qualified L2 export name supplying `cfg` (printed by gate). -/
  cfgSource : String
  /-- ABI-bound public register/field list (printed by gate). -/
  pub : List Loc
  /-- ABI-bound public physical memory predicate (printed by gate). -/
  pubMem : Nat → Prop
  /-- Entry invariant (constrained by `InvAdmissibleV4`). -/
  inv : State → Prop
  /-- Public DIT PC window `[lo, hi)`. -/
  win : PCWindow
  /-- ABI residue policy + finite bounded output memory regions. -/
  pol : ResiduePolicy
  outRegions : List MemRegion
  /-- ABI return outputs for FR0/FR1/FR2 (`OutSpecWellFormed`). -/
  outLocs : List Loc
  outMem : List MemRegion
  /-- Reference state function from the target's functional spec theorem. -/
  refState : State → State
  /-- Cited Lean name of the target's functional spec theorem (printed by gate). -/
  specTheoremName : String
  /-- Output-check PCs, abort PC, and decided check predicates for FR0/FR1. -/
  checkPC₁ : BitVec 64
  checkPC₂ : BitVec 64
  abortPC : BitVec 64
  checkVal₁ : State → State → Bool
  checkVal₂ : State → State → Bool

/-- Canonical CT0 claim over `modelCycleStep`. -/
def ClaimCard.HoldsCT0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT0V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv

/-- Canonical CT1 claim over `modelCycleStep`. -/
def ClaimCard.HoldsCT1 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT1V4 card.cfg card.img card.win (modelCycleStep real) card.pub card.pubMem card.inv

/-- Canonical CT2.R0..R4 claims over `modelCycleStep`. -/
def ClaimCard.HoldsCT2_R0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R0_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R1 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R1_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R2 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R2_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R3 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R3_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R4 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R4_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

/-- Canonical CT-S0 claim over `modelCycleStep`. -/
def ClaimCard.HoldsCT_S0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT_S0_V4 card.cfg card.img (modelCycleStep real) card.pubMem card.inv card.entryPC

/-- Canonical FR0 / FR1 / FR2 claims over `modelCycleStep`. -/
def ClaimCard.HoldsFR0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  FR0_V4 card.img (modelCycleStep real) card.inv card.checkPC₁ card.abortPC
    card.refState card.outLocs card.outMem card.checkVal₁

def ClaimCard.HoldsFR1 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  FR1_V4 card.img (modelCycleStep real) card.inv card.checkPC₁ card.checkPC₂ card.abortPC
    card.refState card.outLocs card.outMem card.checkVal₁ card.checkVal₂

def ClaimCard.HoldsFR2 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  FR2_V4 card.img (modelCycleStep real) card.inv card.abortPC card.outLocs card.outMem


/-! ## MED-T / MED-U / HIGH-Q (V5) Addition: Typed `ClaimCardV5`

* **MED-T**: `ClaimCardV5 chipCfg specRel` binds `cfg` to the L2 chip export
  `chipCfg` by a typed equality proof (`cfgEq : card.cfg = chipCfg`) and binds
  `card.refState` to `specRel` by a typed witness (`specHolds : specRel
  card.refState`), rather than relying on unchecked `String`s.
* **MED-U**: the release gate MUST print `card.pub`, `card.pubMem`, `card.pol`,
  `card.outRegions`, `card.outLocs`, and `card.outMem` alongside the target
  function's ELF/ABI signature.
* **HIGH-Q**: all `ClaimCardV5.Holds*` predicates use the V5 (`∀-liveness`)
  contracts over `modelCycleStep real`.
-/

structure ClaimCardV5 (chipCfg : GradeConfig) (specRel : (State → State) → Prop) where
  card : ClaimCard
  /-- Typed binding to the L2 chip export (e.g. `gb10GradeConfig`). -/
  cfgEq : card.cfg = chipCfg
  /-- Typed binding of `card.refState` to the target's functional spec. -/
  specHolds : specRel card.refState

def ClaimCardV5.HoldsCT0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT0V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem c.card.inv

def ClaimCardV5.HoldsCT1 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT1V5 c.card.cfg c.card.img c.card.win (modelCycleStep real)
    c.card.pub c.card.pubMem c.card.inv

def ClaimCardV5.HoldsCT2_R0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R0_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R1 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R1_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R2 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R2_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R3 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R3_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R4 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R4_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT_S0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT_S0_V5 c.card.cfg c.card.img (modelCycleStep real)
    c.card.pubMem c.card.inv c.card.entryPC

def ClaimCardV5.HoldsFR0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  FR0_V5 c.card.img (modelCycleStep real) c.card.inv c.card.checkPC₁ c.card.abortPC
    c.card.refState c.card.outLocs c.card.outMem c.card.checkVal₁

def ClaimCardV5.HoldsFR1 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  FR1_V5 c.card.img (modelCycleStep real) c.card.inv c.card.checkPC₁ c.card.checkPC₂
    c.card.abortPC c.card.refState c.card.outLocs c.card.outMem
    c.card.checkVal₁ c.card.checkVal₂

def ClaimCardV5.HoldsFR2 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  FR2_V5 c.card.img (modelCycleStep real) c.card.inv c.card.abortPC
    c.card.outLocs c.card.outMem


/-! ## MED-U (D527) Addition: Typed `AbiSignature` & `TypedClaimCard`

Mechanically enforces the binding between a `ClaimCardV5`'s `pub`, `pubMem`,
`outLocs`, `outMem`, `pol`, and `outRegions` and the target function's typed
`AbiSignature` inside Lean (D527: enforced by type, no unbuilt external gate).
-/

/-- Typed ABI function signature for mechanical claim-card binding (MED-U). -/
structure AbiSignature where
  pubInRegs : List Loc
  pubInMem : Nat → Prop
  retOutRegs : List Loc
  retOutMem : List MemRegion
  unchangedRegs : List Loc
  declSecretOutRegs : List Loc
  declSecretOutMem : List MemRegion

/-- Mechanical equality binding `ClaimCardV5` fields to `sig : AbiSignature`. -/
def ClaimCardV5.MatchesAbi {chipCfg specRel}
    (c : ClaimCardV5 chipCfg specRel) (sig : AbiSignature) : Prop :=
  c.card.pub = sig.pubInRegs ∧
  c.card.pubMem = sig.pubInMem ∧
  c.card.outLocs = sig.retOutRegs ∧
  c.card.outMem = sig.retOutMem ∧
  c.card.pol.unchangedOutRegs = sig.unchangedRegs ∧
  c.card.pol.declSecretOutRegs = sig.declSecretOutRegs ∧
  c.card.outRegions = sig.declSecretOutMem

/-- **Fully Typed Release Claim Card (MED-S + MED-T + MED-U closed)**:
    Mechanically binds `step := modelCycleStep real`, `cfg = chipCfg`,
    `specRel refState`, and `base.MatchesAbi sig` inside Lean's type system. -/
structure TypedClaimCard (chipCfg : GradeConfig)
    (specRel : (State → State) → Prop) (sig : AbiSignature) where
  base : ClaimCardV5 chipCfg specRel
  abiMatch : base.MatchesAbi sig


/-! ## MED-U' (Option a) Addition: Typed AAPCS64 Prototype (`AbiProto`,
    `AbiSignature.ofProto`, `ProtoClaimCard`)

Derives `AbiSignature` mechanically from a typed AAPCS64 function prototype
(`AbiProto`) so no self-copied `r2_selfSig` can be supplied:
* `pubInRegs ⊆ x0..x7 / v0..v7` + `SP_EL0` + `x30` (LR);
* `retOutRegs ⊆ x0..x1 / x8 / v0..v3`;
* `unchangedRegs ⊆ x0..x7` (callee-saved `x19..x30 + SP_EL0` are already
  enforced unchanged by `CT2_R0_V5`);
* `declSecretOutRegions` cleanly names the declared-secret output memory
  region list (closing the LOW naming nit).
-/

/-- Argument / return security classification in an AAPCS64 prototype. -/
inductive ArgSec where
  | pub
  | sec

/-- AAPCS64 argument class. -/
inductive ArgKind where
  | gpr (lbl : ArgSec)
  | simd (lbl : ArgSec)
  | ptr (base : Nat) (size : Nat) (lbl : ArgSec)

/-- AAPCS64 return value class (`x0..x1`, `x8` indirect result, `v0..v3`). -/
inductive RetKind where
  | void
  | gpr1 (lbl : ArgSec)
  | gpr2 (lbl : ArgSec)
  | indirectPtr (base : Nat) (size : Nat) (lbl : ArgSec)
  | simd1 (lbl : ArgSec)
  | simd4 (lbl : ArgSec)

/-- Typed AAPCS64 function prototype (MED-U'). -/
structure AbiProto where
  args : List ArgKind
  pubInMem : Nat → Prop
  ret : RetKind
  /-- Argument register indices in `0..7` declared returned unchanged. -/
  unchangedArgIndices : List Nat

/-- Assign AAPCS64 public input registers (`⊆ x0..x7 / v0..v7`) from `args`. -/
def AbiProto.pubArgLocsAux : List ArgKind → Nat → Nat → List Loc
  | [], _, _ => []
  | .gpr .pub :: rest, gi, vi =>
      let cur := if h : gi < 8 then
        [.gpr ⟨gi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))⟩]
      else []
      cur ++ pubArgLocsAux rest (gi + 1) vi
  | .gpr .sec :: rest, gi, vi => pubArgLocsAux rest (gi + 1) vi
  | .ptr _ _ .pub :: rest, gi, vi =>
      let cur := if h : gi < 8 then
        [.gpr ⟨gi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))⟩]
      else []
      cur ++ pubArgLocsAux rest (gi + 1) vi
  | .ptr _ _ .sec :: rest, gi, vi => pubArgLocsAux rest (gi + 1) vi
  | .simd .pub :: rest, gi, vi =>
      let cur := if h : vi < 8 then
        [.vlow ⟨vi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 23))⟩]
      else []
      cur ++ pubArgLocsAux rest gi (vi + 1)
  | .simd .sec :: rest, gi, vi => pubArgLocsAux rest gi (vi + 1)

/-- Return output registers derived from `RetKind` (`⊆ x0..x1 / x8 / v0..v3`). -/
def RetKind.outRegs : RetKind → List Loc
  | .void => []
  | .gpr1 _ => [.gpr ⟨0, Nat.zero_lt_succ 30⟩]
  | .gpr2 _ => [.gpr ⟨0, Nat.zero_lt_succ 30⟩, .gpr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 29)⟩]
  | .indirectPtr _ _ _ => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
  | .simd1 _ => [.vlow ⟨0, Nat.zero_lt_succ 31⟩]
  | .simd4 _ => ((List.finRange 32).filter (fun i => i.val < 4)).map Loc.vlow

/-- Return output memory regions derived from `RetKind`. -/
def RetKind.outMem : RetKind → List MemRegion
  | .indirectPtr base size _ => [⟨base, size⟩]
  | _ => []

/-- Declared-secret return registers (`⊆ x0..x1 / x8`) derived from `RetKind`. -/
def RetKind.declSecretRegs : RetKind → List Loc
  | .gpr1 .sec => [.gpr ⟨0, Nat.zero_lt_succ 30⟩]
  | .gpr2 .sec => [.gpr ⟨0, Nat.zero_lt_succ 30⟩, .gpr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 29)⟩]
  | .indirectPtr _ _ .sec => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
  | _ => []

/-- Declared-secret output memory regions (clean alias for LOW naming nit). -/
def AbiProto.declSecretOutRegions (p : AbiProto) : List MemRegion :=
  match p.ret with
  | .indirectPtr base size .sec => [⟨base, size⟩]
  | _ => []

/-- **MED-U'**: derive `AbiSignature` mechanically from `p : AbiProto`. -/
def AbiSignature.ofProto (p : AbiProto) : AbiSignature :=
  { pubInRegs :=
      [.gpr ⟨30, Nat.lt_succ_self 30⟩, .field .SP_EL0] ++
      AbiProto.pubArgLocsAux p.args 0 0
  , pubInMem := p.pubInMem
  , retOutRegs := p.ret.outRegs
  , retOutMem := p.ret.outMem
  , unchangedRegs :=
      ((List.finRange 31).filter (fun i =>
        i.val ≤ 7 && p.unchangedArgIndices.contains i.val)).map Loc.gpr
  , declSecretOutRegs := p.ret.declSecretRegs
  , declSecretOutMem := p.declSecretOutRegions }

/-- **Prototype-Bound Release Claim Card (MED-U' closed)**:
    Forces `TypedClaimCard` to match `AbiSignature.ofProto proto` (no
    self-copied `r2_selfSig` possible). -/
structure ProtoClaimCard (chipCfg : GradeConfig)
    (specRel : (State → State) → Prop) (proto : AbiProto) where
  typed : TypedClaimCard chipCfg specRel (AbiSignature.ofProto proto)


/-! ## MED-U'' Addition: Split Pointer/Pointee Labels & Derived Memory Secrecy

Closes Reviewer-2 `MED-U''` (PlantGr12 `r2_key_public` / `r2_secptr_regs`) and
`LOW-1`:
* `ArgKindV2.ptr (ptrLbl dataLbl : ArgSec) (base size : Nat)` and
  `RetKindV2.indirectPtr (ptrLbl dataLbl : ArgSec) (base size : Nat)` separate
  the POINTER register's label (`ptrLbl`) from the POINTEE buffer's label
  (`dataLbl`), expressing "public pointer to a secret buffer".
* `AbiSignature.ofProtoV2` derives `pubInMem := fun pa => ¬ inMemRegions
  p.secretDataRegions pa ∧ p.basePubMem pa`, so NO `.sec` data region can ever
  be made public even if `basePubMem := fun _ => True`.
* `AbiProtoV2.PtrRegBindings` ties each pointer argument's `[base, base+size)`
  region to its entry register `x_i = BitVec.ofNat 64 base` (and `indirectPtr`
  to `x8 = BitVec.ofNat 64 base`).
* **LOW-1 note**: `RetKindV2.simd1 .sec` / `simd4 .sec` have no CT2
  declared-secret register form yet because `ResiduePolicy.WellFormedV2`
  restricts `declSecretOutRegs ⊆ x0..x8`.
-/

/-- AAPCS64 argument class with independent pointer and pointee labels. -/
inductive ArgKindV2 where
  | gpr (lbl : ArgSec)
  | simd (lbl : ArgSec)
  | ptr (ptrLbl dataLbl : ArgSec) (base size : Nat)

/-- AAPCS64 return class with independent pointer and pointee labels for
    `indirectPtr` (`x8`). Note (LOW-1): secret SIMD returns (`v0..v3`) have no
    CT2 declared-secret register form yet (`WellFormedV2` caps to `x0..x8`). -/
inductive RetKindV2 where
  | void
  | gpr1 (lbl : ArgSec)
  | gpr2 (lbl : ArgSec)
  | indirectPtr (ptrLbl dataLbl : ArgSec) (base size : Nat)
  | simd1 (lbl : ArgSec)
  | simd4 (lbl : ArgSec)

/-- Typed AAPCS64 function prototype V2 (MED-U''). -/
structure AbiProtoV2 where
  args : List ArgKindV2
  /-- Caller-supplied base public memory (intersected with `¬ secretDataRegions`). -/
  basePubMem : Nat → Prop
  ret : RetKindV2
  unchangedArgIndices : List Nat

/-- Assign AAPCS64 public input registers (`⊆ x0..x7 / v0..v7`) using `ptrLbl`. -/
def AbiProtoV2.pubArgLocsAux : List ArgKindV2 → Nat → Nat → List Loc
  | [], _, _ => []
  | .gpr .pub :: rest, gi, vi =>
      let cur := if h : gi < 8 then
        [.gpr ⟨gi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))⟩]
      else []
      cur ++ pubArgLocsAux rest (gi + 1) vi
  | .gpr .sec :: rest, gi, vi => pubArgLocsAux rest (gi + 1) vi
  | .ptr .pub _ _ _ :: rest, gi, vi =>
      let cur := if h : gi < 8 then
        [.gpr ⟨gi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))⟩]
      else []
      cur ++ pubArgLocsAux rest (gi + 1) vi
  | .ptr .sec _ _ _ :: rest, gi, vi => pubArgLocsAux rest (gi + 1) vi
  | .simd .pub :: rest, gi, vi =>
      let cur := if h : vi < 8 then
        [.vlow ⟨vi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 23))⟩]
      else []
      cur ++ pubArgLocsAux rest gi (vi + 1)
  | .simd .sec :: rest, gi, vi => pubArgLocsAux rest gi (vi + 1)

/-- Collect all `.sec` pointee buffer regions from `args`. -/
def AbiProtoV2.argSecretRegions : List ArgKindV2 → List MemRegion
  | [] => []
  | .ptr _ .sec base size :: rest => ⟨base, size⟩ :: argSecretRegions rest
  | _ :: rest => argSecretRegions rest

/-- All `.sec` pointee data regions (argument buffers + secret `indirectPtr`). -/
def AbiProtoV2.secretDataRegions (p : AbiProtoV2) : List MemRegion :=
  AbiProtoV2.argSecretRegions p.args ++
  match p.ret with
  | .indirectPtr _ .sec base size => [⟨base, size⟩]
  | _ => []

/-- Entry-register pointer bindings: for each `.ptr _ _ base _` at GPR index
    `gi < 8`, `inv s → s.regs.gpr[gi] = BitVec.ofNat 64 base`. -/
def AbiProtoV2.argPtrBindingsAux (inv : State → Prop) : List ArgKindV2 → Nat → Prop
  | [], _ => True
  | .ptr _ _ base _ :: rest, gi =>
      (if h : gi < 8 then
        ∀ s : State, inv s →
          s.regs.gpr[gi]'(Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))) =
            BitVec.ofNat 64 base
       else True) ∧
      argPtrBindingsAux inv rest (gi + 1)
  | .gpr _ :: rest, gi => argPtrBindingsAux inv rest (gi + 1)
  | .simd _ :: rest, gi => argPtrBindingsAux inv rest gi

/-- Full pointer-to-register binding for `args` and `ret` (`x8` for `indirectPtr`). -/
def AbiProtoV2.PtrRegBindings (p : AbiProtoV2) (inv : State → Prop) : Prop :=
  AbiProtoV2.argPtrBindingsAux inv p.args 0 ∧
  match p.ret with
  | .indirectPtr _ _ base _ =>
      ∀ s : State, inv s →
        s.regs.gpr[8]'(Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)) = BitVec.ofNat 64 base
  | _ => True

def RetKindV2.outRegs : RetKindV2 → List Loc
  | .void => []
  | .gpr1 _ => [.gpr ⟨0, Nat.zero_lt_succ 30⟩]
  | .gpr2 _ => [.gpr ⟨0, Nat.zero_lt_succ 30⟩, .gpr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 29)⟩]
  | .indirectPtr _ _ _ _ => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
  | .simd1 _ => [.vlow ⟨0, Nat.zero_lt_succ 31⟩]
  | .simd4 _ => ((List.finRange 32).filter (fun i => i.val < 4)).map Loc.vlow

def RetKindV2.outMem : RetKindV2 → List MemRegion
  | .indirectPtr _ _ base size => [⟨base, size⟩]
  | _ => []

def RetKindV2.declSecretRegs : RetKindV2 → List Loc
  | .gpr1 .sec => [.gpr ⟨0, Nat.zero_lt_succ 30⟩]
  | .gpr2 .sec => [.gpr ⟨0, Nat.zero_lt_succ 30⟩, .gpr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 29)⟩]
  | .indirectPtr .sec _ _ _ => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
  | _ => []

def AbiProtoV2.declSecretOutRegions (p : AbiProtoV2) : List MemRegion :=
  match p.ret with
  | .indirectPtr _ .sec base size => [⟨base, size⟩]
  | _ => []

/-- **MED-U''**: derive `AbiSignature` from `AbiProtoV2` with `pubInMem`
    mechanically excluding every `.sec` pointee buffer region. -/
def AbiSignature.ofProtoV2 (p : AbiProtoV2) : AbiSignature :=
  { pubInRegs :=
      [.gpr ⟨30, Nat.lt_succ_self 30⟩, .field .SP_EL0] ++
      (match p.ret with
       | .indirectPtr .pub _ _ _ => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
       | _ => []) ++
      AbiProtoV2.pubArgLocsAux p.args 0 0
  , pubInMem := fun pa => ¬ inMemRegions p.secretDataRegions pa ∧ p.basePubMem pa
  , retOutRegs := p.ret.outRegs
  , retOutMem := p.ret.outMem
  , unchangedRegs :=
      ((List.finRange 31).filter (fun i =>
        i.val ≤ 7 && p.unchangedArgIndices.contains i.val)).map Loc.gpr
  , declSecretOutRegs := p.ret.declSecretRegs
  , declSecretOutMem := p.declSecretOutRegions }

/-- **Prototype-Bound Release Claim Card V2 (MED-U'' closed)**:
    Mechanically binds BOTH registers and pointee memory secrecy via
    `AbiSignature.ofProtoV2 proto` AND binds every pointer buffer's `[base,
    base+size)` to its entry register `x_i` (`x8` for `indirectPtr`). -/
structure ProtoClaimCardV2 (chipCfg : GradeConfig)
    (specRel : (State → State) → Prop) (proto : AbiProtoV2) where
  typed : TypedClaimCard chipCfg specRel (AbiSignature.ofProtoV2 proto)
  ptrBound : proto.PtrRegBindings typed.base.card.inv


/-! ## LOW-2 Scope Note on `ProtoClaimCardV2` (Additive)

* Secrets outside the declared argument/return pointer regions (globals, stack
  frame temporaries, and secrets reached through nested pointers inside structs)
  MUST be excluded via `proto.basePubMem`.
* Each `ProtoClaimCardV2` fixes concrete `base : Nat` addresses per buffer
  placement (a `∀`-base polymorphic form can be layered on top when needed).
-/

end CertiFFI.Grades
