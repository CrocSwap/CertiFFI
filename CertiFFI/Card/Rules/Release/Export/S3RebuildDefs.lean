/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Interface.InstructionBytes

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory

open IsaWitness.Release.Export.CycleKeepsUserOk

namespace CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUserOk

open IsaWitness.Std.Release
set_option autoImplicit false

section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
end

/-- The card's per-pc facts for the next word `codeWord b0 b1 b2 b3` at `u` (one hypothesis per
word). -/
structure NextWordFacts (inv : InventoryWitnesses) (u : State) (b0 b1 b2 b3 : BitVec 8) :
    Prop where
  hcfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc u = some acc ∧
    Translate.InScope u u.regs._PC acc c ∧ c.oaBits < 56
  hal : u.regs._PC.toNat % 4 = 0
  hcode : IsaWitness.Release.Export.CodeFetchView.CodeAtPC u u.regs._PC b0 b1 b2 b3
  hcls : ∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧ (inv k).isSome
  hldxp : LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false
  himp : ImpDefSysWord (codeWord b0 b1 b2 b3) = false
  hesb : EsbWord (codeWord b0 b1 b2 b3) = false
  h357 : WordOK357S (codeWord b0 b1 b2 b3)
  hretry : ∀ f0 f, classifyForm (codeWord b0 b1 b2 b3) = some f0 →
    classifyFormAbove f0.seeIndex (codeWord b0 b1 b2 b3) = some f → (inv f).isSome

end CertiFFI.Card.Rules.Release.Export.S3Rebuild
