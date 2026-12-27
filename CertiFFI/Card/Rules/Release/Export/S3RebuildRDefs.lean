/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Interface.InstructionBytes

open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
@[expose] public noncomputable section

open IsaWitness.Release.Export.CycleKeepsUserOk

namespace CertiFFI.Card.Rules.Release.Export.S3RebuildR
open IsaWitness.Release.Export.CodeFetchView
open Sail ArmFull

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Release

open IsaWitness.Release.Export.CycleKeepsUserOk

set_option autoImplicit false

/-- The card's per-pc facts for the next word at `u`, **without residency** (`NextWordFacts` with
`hcode` replaced). `hcfg` adds two facts of the fetch translation at `u`'s PC: it has no residual
(no executable Device leaf, no fault that may set AF), and if it succeeds, the 4 bytes it reaches
are backed and not MMIO. Both hold when the page is absent (the walk faults). `hword`: any word
the EL0 fetch at the PC returns is the code word (a value fact over the fetch path; no claim that a
word is returned). -/
structure NextWordFactsR (inv : InventoryWitnesses) (u : State) (b0 b1 b2 b3 : BitVec 8) :
    Prop where
  hcfg : ∃ (c : Cfg) (acc : AccessDescriptor), ifetchAcc u = some acc ∧
    InScope u u.regs._PC acc c ∧ c.oaBits < 56 ∧
    (translate c (memOf u) fetchAccess u.regs._PC).residuals = [] ∧
    ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
      ∀ i < 4, isMMIO (pa + i) = false ∧ ((applyUpdate c.ee u.mem up).get? (pa + i)).isSome
  hal : u.regs._PC.toNat % 4 = 0
  hword : ∀ x, fetchWord? u u.regs._PC = some x → x = codeWord b0 b1 b2 b3
  hcls : ∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧ (inv k).isSome
  hldxp : LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false
  himp : ImpDefSysWord (codeWord b0 b1 b2 b3) = false
  hesb : EsbWord (codeWord b0 b1 b2 b3) = false
  h357 : WordOK357S (codeWord b0 b1 b2 b3)
  hretry : ∀ f0 f, classifyForm (codeWord b0 b1 b2 b3) = some f0 →
    classifyFormAbove f0.seeIndex (codeWord b0 b1 b2 b3) = some f → (inv f).isSome

/-- The S3 start at `s` when every fetch alternative faults (S3's `.fault` arm): `Start` without
the successful fetch, and the fault. A conclusion only (a `def`, not a hypothesis bundle). -/
def FaultStart (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State)
    (c : Cfg) (acc : AccessDescriptor) : Prop :=
  S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv (seeReset s) c acc ∧
  CfgScope (seeReset s) ∧ WitnessedRetry inv (seeReset s) c acc ∧
  S3RunScope real @LandScopeQ357S inv (seeReset s) ∧
  S3RetryScope real @LandScopeQ357S inv (seeReset s) ∧
  (∃ k lvl,
    ∀ alt ∈ (translate c (memOf (seeReset s)) fetchAccess (seeReset s).regs._PC).alts,
      alt.outcome = .fault k lvl) ∧
  CycleReadyKept (seeReset s) ∧ userP (seeReset s)

end CertiFFI.Card.Rules.Release.Export.S3RebuildR
