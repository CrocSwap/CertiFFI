/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.SiteInputs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.NonRaisers
public import CertiFFI.Card.Walk.Inverted
public import CertiFFI.Card.Entry.NopRetry
public import CertiFFI.Card.Interrupt.Entry.Dispatch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine OSWitness.Linux
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The remaining branch/return positions (comparator `ret`; retired v2 allocator/isCanonical words dropped in D2975). -/
inductive ControlWord : BitVec 32 → Prop where
  | comparator : ControlWord (words 34)

theorem ControlWord.split {w : BitVec 32} (h : ControlWord w) : BranchWord w ∨ MrsWord w := by
  cases h with
  | comparator => exact .inl (.ret (by decide +kernel))

theorem plainComparator {i : Nat} (hi : i < 35) :
    (words i).extractLsb' 12 20 ≠ 0xD69F0#20 := by
  have all : ∀ j ∈ List.range 35,
      (words j).extractLsb' 12 20 ≠ 0xD69F0#20 := by decide +kernel
  exact all i (List.mem_range.mpr hi)

def Dispatch (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (entry : State) : Prop :=
  ∀ {p : RunStep} {w : BitVec 32}, RowEvidence P p w →
    (Translate.el0FetchPA? entry p.pre.regs._PC).isSome → SiteProof P p w ∨ ControlWord w → CertiFFI.Card.Interrupt.Form P Config k p

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
