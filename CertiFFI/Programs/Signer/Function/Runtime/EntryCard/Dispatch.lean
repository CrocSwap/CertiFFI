/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.SiteInputs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.NonRaisers
public import CertiFFI.Card.Walk.Inverted
public import CertiFFI.Card.Entry.NopRetry

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine OSWitness.Linux
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

/-- All non-control rows have a decoder proof for any handler kit and
any pair of machine inputs satisfying its register and call conditions. -/
def SiteProof (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  ∀ {m a : State} {Rel : State → State → Prop}
    {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop},
    SiteInputs P p m a Rel Stop R @okCall → Register.SPESampleInFlight.get m.regs = false →
    SiteAt Rat Rel Stop R @okCall m a w

/-- The remaining branch/return positions (comparator `ret`; retired v2 allocator/isCanonical words dropped in D2975). -/
inductive ControlWord : BitVec 32 → Prop where
  | comparator : ControlWord (words 34)

inductive MrsWord : BitVec 32 → Prop where

open IsaWitness.Forms.Impl.Forms.Branch in
inductive BranchWord : BitVec 32 → Prop where
  | comparator : BranchWord (words 34)
  | jump {w : BitVec 32} : B.encode (w.extractLsb' 0 26) = w → BranchWord w
  | link {w : BitVec 32} : BL.encode (w.extractLsb' 0 26) = w → BranchWord w
  | ret {w : BitVec 32} : RET.encode ⟨w.extractLsb' 5 5⟩ = w → BranchWord w
  | compare {w : BitVec 32} : CBZ.encode ⟨w.extractLsb' 31 1,w.extractLsb' 5 19,w.extractLsb' 0 5⟩ = w → BranchWord w
  | compareNonzero {w : BitVec 32} : CBNZ.encode ⟨w.extractLsb' 31 1,w.extractLsb' 5 19,w.extractLsb' 0 5⟩ = w → BranchWord w
  | bitZero {w : BitVec 32} : TBZ.encode ⟨w.extractLsb' 31 1,w.extractLsb' 19 5,w.extractLsb' 5 14,w.extractLsb' 0 5⟩ = w → BranchWord w
  | bitNonzero {w : BitVec 32} : TBNZ.data.encode ⟨w.extractLsb' 31 1,w.extractLsb' 19 5,w.extractLsb' 5 14,w.extractLsb' 0 5⟩ = w → BranchWord w
  | cond {w : BitVec 32} : BCond.encode ⟨w.extractLsb' 5 19,w.extractLsb' 0 4⟩ = w → BranchWord w

theorem ControlWord.split {w : BitVec 32} (h : ControlWord w) : BranchWord w ∨ MrsWord w := by
  cases h with
  | comparator => exact .inl .comparator

theorem plainComparator {i : Nat} (hi : i < 35) :
    (words i).extractLsb' 12 20 ≠ 0xD69F0#20 := by
  have all : ∀ j ∈ List.range 35,
      (words j).extractLsb' 12 20 ≠ 0xD69F0#20 := by decide +kernel
  exact all i (List.mem_range.mpr hi)

structure RowEvidence (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop where
  ref : Reference P p w
  clean : CleanSpan p p.pre.regs._PC 4
  bt : p.pre.regs.PSTATE.BTYPE = 0#2
  next : Register.BTypeNext.get (seeReset p.pre).regs = 0#2
  plain : w.extractLsb' 12 20 ≠ 0xD69F0#20
  startAndEnd : ∃ inv : InventoryWitnesses,
    (∀ f W, inv f = some W → fullInventory f = some W) ∧
    (∃ c acc f, S3Rebuild.Start Rat inv p.pre c acc w f) ∧
    ∃ a b d, CertiFFI.Card.Walk.Decoded (inv := inv) p.pre p.post w a b d ∧
      ((__DecodeA64 (real := Rat) a.regs._PC.toNat w : SailM Unit) a = .ok () b →
        (∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
          Agree [l] b.regs p.post.regs) ∧ BttNotReset b.regs)

theorem RowEvidence.ofReady {P : VA → Prop} {p : RunStep} {pc : VA} {w : BitVec 32}
    (ref : Reference P p w) (ready : CertiFFI.Card.Walk.Ready p.pre pc w)
    (clean : CleanSpan p p.pre.regs._PC 4) (bt : p.pre.regs.PSTATE.BTYPE = 0#2)
    (nr : CertiFFI.Card.Entry.NoRetryWord w)
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20) : RowEvidence P p w :=
  ⟨ref,clean,bt,ready.next,plain,fullInventory,fun _ _ h => h,ready.start,nr.ended ready bt ref.cycle ref.elPost⟩

def Dispatch (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (entry : State) : Prop :=
  ∀ {p : RunStep} {w : BitVec 32}, RowEvidence P p w →
    (Translate.el0FetchPA? entry p.pre.regs._PC).isSome → SiteProof P p w ∨ ControlWord w → CertiFFI.Card.Interrupt.Form P Config k p

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
