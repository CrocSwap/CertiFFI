/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.SiteInputs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.NonRaisers
public import CertiFFI.Card.Walk.Inverted

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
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

/-- The remaining branch, return and system-register positions. -/
inductive ControlWord : BitVec 32 → Prop where
  | alloc {i : Nat} : i ∈ [3,16,26] → ControlWord (Alloc.warmWord i)
  | free {i : Nat} : i ∈ [3,5,7,8,17,19,21,28,29] → ControlWord (FreeObj.words i)
  | caller {i : Nat} : i ∈ [12,14,25,35,39,41,42,52] → ControlWord (word i)
  | comparator : ControlWord (words 34)


inductive MrsWord : BitVec 32 → Prop where
  | alloc : MrsWord (Alloc.warmWord 3)
  | free : MrsWord (FreeObj.words 19)

inductive BranchWord : BitVec 32 → Prop where
  | alloc {i : Nat} : i ∈ [16,26] → BranchWord (Alloc.warmWord i)
  | free {i : Nat} : i ∈ [3,5,7,8,17,21,28,29] → BranchWord (FreeObj.words i)
  | caller {i : Nat} : i ∈ [12,14,25,35,39,41,42,52] → BranchWord (word i)
  | comparator : BranchWord (words 34)

theorem ControlWord.split {w : BitVec 32} (h : ControlWord w) : BranchWord w ∨ MrsWord w := by
  cases h with
  | alloc hit =>
    rcases List.mem_cons.mp hit with rfl|tail
    · exact .inr .alloc
    · exact .inl (.alloc tail)
  | free hit =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with h|h|h|h|h|rfl|h|h|h
    all_goals first | exact .inr .free | exact .inl (.free (by simp [h]))
  | caller hit => exact .inl (.caller hit)
  | comparator => exact .inl .comparator

theorem plainCaller {i : Nat} (hi : i ∈ callerIndices) :
    (word i).extractLsb' 12 20 ≠ 0xD69F0#20 := by
  have all : ∀ j ∈ callerIndices,
      (word j).extractLsb' 12 20 ≠ 0xD69F0#20 := by decide +kernel
  exact all i hi

theorem plainComparator {i : Nat} (hi : i < 35) :
    (words i).extractLsb' 12 20 ≠ 0xD69F0#20 := by
  have all : ∀ j ∈ List.range 35,
      (words j).extractLsb' 12 20 ≠ 0xD69F0#20 := by decide +kernel
  exact all i (List.mem_range.mpr hi)

theorem plainAlloc {i : Nat} (hi : i < 27) :
    (Alloc.warmWord i).extractLsb' 12 20 ≠ 0xD69F0#20 := by
  have all : ∀ j ∈ List.range 27,
      (Alloc.warmWord j).extractLsb' 12 20 ≠ 0xD69F0#20 := by decide +kernel
  exact all i (List.mem_range.mpr hi)

theorem plainFree {i : Nat} (hi : i < 30) :
    (FreeObj.words i).extractLsb' 12 20 ≠ 0xD69F0#20 := by
  have all : ∀ j ∈ List.range 30,
      (FreeObj.words j).extractLsb' 12 20 ≠ 0xD69F0#20 := by decide +kernel
  exact all i (List.mem_range.mpr hi)

structure RowEvidence (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop where
  ref : Reference P p w
  clean : CleanSpan p p.pre.regs._PC 4
  bt : p.pre.regs.PSTATE.BTYPE = 0#2
  next : Register.BTypeNext.get (seeReset p.pre).regs = 0#2
  plain : w.extractLsb' 12 20 ≠ 0xD69F0#20
  nonRaiser : CardNoRetry.NonRaiserWord w = true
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
    (nr : CardNoRetry.NonRaiserWord w = true)
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20) : RowEvidence P p w :=
  ⟨ref,clean,bt,ready.next,plain,nr,fullInventory,fun _ _ h => h,ready.start,ready.ended nr ref.cycle ref.elPost⟩

def Dispatch (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (entry : State) : Prop :=
  ∀ {p : RunStep} {w : BitVec 32}, RowEvidence P p w →
    (Translate.el0FetchPA? entry p.pre.regs._PC).isSome → SiteProof P p w ∨ ControlWord w → CertiFFI.Card.Interrupt.Form P Config k p

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
