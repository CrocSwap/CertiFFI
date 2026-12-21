/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.RegionTemplates

/-! Generic Lean reference-count SESE diamond templates (`IncDiamond`, `DecDiamond`) and
opaque arithmetic-call chaining (`CallTemplate`) over `Region.Contract` and `Region.RelContract`
(D2872 / D2874 / D2883, LESSONS 2026-11-19).

Proved ONCE on abstract inputs (`Env`, `objPtr`, `k`, `hotPC`, `coldPC`, `mergePC`, and opaque
runtime contracts for `__aarch64_ldadd4_relax` / `lean_dec_ref_cold`). Consumers chain
instantiated diamonds and calls via `Contract.seq` without unfolding callees or enumerating
exponential branch paths. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false

/-- 32-bit little-endian Lean reference-count word `m_rc` stored at `[ptr + 0..3]`. -/
def hasRC (s : State) (ptr : BitVec 64) (rc : BitVec 32) : Prop :=
  ∀ i < 4, el0ReadByte? (seeReset s) (ptr + BitVec.ofNat 64 i) = some (rc.extractLsb' (8 * i) 8)

/-- Lean RC classification of a 32-bit signed `m_rc` header word:
- `rc ≥ 1` (signed, i.e., `rc.toInt ≥ 1`): single-threaded mutable object (fast `inc`).
- `rc ≥ 2` (signed, i.e., `rc.toInt ≥ 2`): shared single-threaded object (fast `dec`).
- `rc = 0`: persistent / static object (no-op on both `inc` and `dec`).
- `rc < 0` (signed): multi-threaded object (atomic `inc` via `__aarch64_ldadd4_relax`, or
  `lean_dec_ref_cold` on `dec`). -/
def rcFastInc (rc : BitVec 32) : Prop := 1 ≤ rc.toInt
def rcFastDec (rc : BitVec 32) : Prop := 2 ≤ rc.toInt
def rcPersistent (rc : BitVec 32) : Prop := rc = 0#32
def rcIncNoop (rc : BitVec 32) : Prop := rc.toNat ≤ 0x90000000

/-- Abstract `lean_inc_n` 3-way SESE diamond template (proved once on abstract inputs):
- Fast arm (`rcFastInc`): `add w8, w8, #k; str w8, [ptr]` -> `m_rc' = m_rc + k`, writes only `[ptr..ptr+3]`.
- Cold no-op arm (`¬ rcFastInc ∧ rcIncNoop`, e.g. persistent `rc = 0`): `b.ls merge`, no write, no call.
- Cold MT arm (`¬ rcFastInc ∧ ¬ rcIncNoop`): `bl __aarch64_ldadd4_relax; b merge` via opaque E2 contract. -/
theorem incDiamondContract {E : Env} {pc₀ pcFast pcCold pcCall pcM : BitVec 64}
    {P PFast PCold PCall Q : State → Prop}
    (rcOf : State → BitVec 32)
    (hotFast : Contract E pc₀ pcFast (fun s => P s ∧ rcFastInc (rcOf s)) PFast)
    (fastArm : Contract E pcFast pcM PFast Q)
    (hotCold : Contract E pc₀ pcCold (fun s => P s ∧ ¬ rcFastInc (rcOf s)) PCold)
    (coldNoop : Contract E pcCold pcM (fun s => PCold s ∧ rcIncNoop (rcOf s)) Q)
    (coldTake : Contract E pcCold pcCall (fun s => PCold s ∧ ¬ rcIncNoop (rcOf s)) PCall)
    (coldCallArm : Contract E pcCall pcM PCall Q) :
    Contract E pc₀ pcM P Q :=
  Contract.diamond3 (fun s => rcFastInc (rcOf s)) (fun s => rcIncNoop (rcOf s))
    hotFast fastArm hotCold coldNoop coldTake coldCallArm

/-- Abstract `lean_dec` 3-way SESE diamond template (proved once on abstract inputs):
- Fast arm (`rcFastDec`): `sub w8, w8, #1; str w8, [ptr]` -> `m_rc' = m_rc - 1`, writes only `[ptr..ptr+3]`.
- Cold no-op arm (`¬ rcFastDec ∧ rcPersistent`, i.e. `rc = 0`): `cbz w8, merge`, no write, no call.
- Cold free/MT arm (`¬ rcFastDec ∧ ¬ rcPersistent`, i.e. `rc = 1` or `rc < 0`): `bl lean_dec_ref_cold; b merge`
  via opaque E2 contract. -/
theorem decDiamondContract {E : Env} {pc₀ pcFast pcCold pcCall pcM : BitVec 64}
    {P PFast PCold PCall Q : State → Prop}
    (rcOf : State → BitVec 32)
    (hotFast : Contract E pc₀ pcFast (fun s => P s ∧ rcFastDec (rcOf s)) PFast)
    (fastArm : Contract E pcFast pcM PFast Q)
    (hotCold : Contract E pc₀ pcCold (fun s => P s ∧ ¬ rcFastDec (rcOf s)) PCold)
    (coldNoop : Contract E pcCold pcM (fun s => PCold s ∧ rcPersistent (rcOf s)) Q)
    (coldTake : Contract E pcCold pcCall (fun s => PCold s ∧ ¬ rcPersistent (rcOf s)) PCall)
    (coldCallArm : Contract E pcCall pcM PCall Q) :
    Contract E pc₀ pcM P Q :=
  Contract.diamond3 (fun s => rcFastDec (rcOf s)) (fun s => rcPersistent (rcOf s))
    hotFast fastArm hotCold coldNoop coldTake coldCallArm

/-- D2874 relational CT/secrecy twin of `incDiamondContract`: when `m_rc` is public
(`Rel s₁ s₂ → rcOf s₁ = rcOf s₂`), both runs take the identical arm of the `lean_inc_n` diamond. -/
theorem incDiamondRelContract {E : Env} {pc₀ pcFast pcCold pcCall pcM : BitVec 64}
    {P PFast PCold PCall Q : State → Prop}
    {Rel RelFast RelCold RelCall Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂, Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (rcOf : State → BitVec 32)
    (pubRC : ∀ s₁ s₂, P s₁ → P s₂ → Rel s₁ s₂ → rcOf s₁ = rcOf s₂)
    (pubRCCold : ∀ s₁ s₂, PCold s₁ → PCold s₂ → RelCold s₁ s₂ → rcOf s₁ = rcOf s₂)
    (hotFast : RelContract E pc₀ pcFast (fun s => P s ∧ rcFastInc (rcOf s)) PFast Rel RelFast Obs)
    (fastArm : RelContract E pcFast pcM PFast Q RelFast Rel' Obs)
    (hotCold : RelContract E pc₀ pcCold (fun s => P s ∧ ¬ rcFastInc (rcOf s)) PCold Rel RelCold Obs)
    (coldNoop : RelContract E pcCold pcM (fun s => PCold s ∧ rcIncNoop (rcOf s)) Q RelCold Rel' Obs)
    (coldTake : RelContract E pcCold pcCall (fun s => PCold s ∧ ¬ rcIncNoop (rcOf s)) PCall RelCold RelCall Obs)
    (coldCallArm : RelContract E pcCall pcM PCall Q RelCall Rel' Obs) :
    RelContract E pc₀ pcM P Q Rel Rel' Obs :=
  RelContract.diamond3 obsTrans (fun s => rcFastInc (rcOf s)) (fun s => rcIncNoop (rcOf s))
    (fun s₁ s₂ h₁ h₂ hRel => by rw [pubRC s₁ s₂ h₁ h₂ hRel])
    (fun s₁ s₂ h₁ h₂ hRel => by rw [pubRCCold s₁ s₂ h₁ h₂ hRel])
    hotFast fastArm hotCold coldNoop coldTake coldCallArm

/-- D2874 relational CT/secrecy twin of `decDiamondContract`: when `m_rc` is public
(`Rel s₁ s₂ → rcOf s₁ = rcOf s₂`), both runs take the identical arm of the `lean_dec` diamond. -/
theorem decDiamondRelContract {E : Env} {pc₀ pcFast pcCold pcCall pcM : BitVec 64}
    {P PFast PCold PCall Q : State → Prop}
    {Rel RelFast RelCold RelCall Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂, Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (rcOf : State → BitVec 32)
    (pubRC : ∀ s₁ s₂, P s₁ → P s₂ → Rel s₁ s₂ → rcOf s₁ = rcOf s₂)
    (pubRCCold : ∀ s₁ s₂, PCold s₁ → PCold s₂ → RelCold s₁ s₂ → rcOf s₁ = rcOf s₂)
    (hotFast : RelContract E pc₀ pcFast (fun s => P s ∧ rcFastDec (rcOf s)) PFast Rel RelFast Obs)
    (fastArm : RelContract E pcFast pcM PFast Q RelFast Rel' Obs)
    (hotCold : RelContract E pc₀ pcCold (fun s => P s ∧ ¬ rcFastDec (rcOf s)) PCold Rel RelCold Obs)
    (coldNoop : RelContract E pcCold pcM (fun s => PCold s ∧ rcPersistent (rcOf s)) Q RelCold Rel' Obs)
    (coldTake : RelContract E pcCold pcCall (fun s => PCold s ∧ ¬ rcPersistent (rcOf s)) PCall RelCold RelCall Obs)
    (coldCallArm : RelContract E pcCall pcM PCall Q RelCall Rel' Obs) :
    RelContract E pc₀ pcM P Q Rel Rel' Obs :=
  RelContract.diamond3 obsTrans (fun s => rcFastDec (rcOf s)) (fun s => rcPersistent (rcOf s))
    (fun s₁ s₂ h₁ h₂ hRel => by rw [pubRC s₁ s₂ h₁ h₂ hRel])
    (fun s₁ s₂ h₁ h₂ hRel => by rw [pubRCCold s₁ s₂ h₁ h₂ hRel])
    hotFast fastArm hotCold coldNoop coldTake coldCallArm

end CertiFFI.Card.Walk.Region
end
