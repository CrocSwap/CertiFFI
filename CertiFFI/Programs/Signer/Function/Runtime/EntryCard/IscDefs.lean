/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs

/-! Shared image and byte-span definitions (`Span`, `Apart`, `ImageAt`, `Quiet`) used by
entry witnesses, wrappers, and libc text bindings (D2975: retired `IsCanonical`/`IscRt`/`XI`). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Machine
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (seeReset)
set_option autoImplicit false

/-- A byte range: first address and length. -/
abbrev Span := VA × Nat

/-- Two ranges share no address, as numbers (no wrap is assumed elsewhere). -/
def Apart (x y : Span) : Prop := x.1.toNat + x.2 ≤ y.1.toNat ∨ y.1.toNat + y.2 ≤ x.1.toNat

instance (x y : Span) : Decidable (Apart x y) := by unfold Apart; infer_instance

/-- The pinned image at entry: the file's read-only data, its text as a
fetchable code image with backed walks, and the relocated slots that lead
to the modulus object. -/
structure ImageAt (r : LaunchRecord) (s : State) : Prop where
  readOnly : ∀ j < Facts.load0Filesz, ∃ b, hexByteAt SignerImage.seg0 j = some b ∧
    userMem s (Seal.addr r (Facts.load0Vaddr + j)) = some b
  text : Step.CodeImg (seeReset s) (Seal.addr r Facts.load1Vaddr) Facts.load1Filesz
    (fun j => (hexByteAt SignerImage.seg1 j).getD 0)
  got : Seal.WordAt s (Seal.addr r Facts.got.dataSlot) (Seal.addr r Facts.dataSlot)
  slot : Seal.WordAt s (Seal.addr r Facts.dataSlot) (Seal.addr r Facts.dataSlot.value)
  bound : r.base.toNat + Facts.load2Vaddr + Facts.load2Memsz ≤ 2^55
  aligned : r.base.toNat % 4096 = 0

/-- System facts the callees' entries need beyond `EntryS`. -/
structure Quiet (s : State) : Prop where
  btype : s.regs.PSTATE.BTYPE = 0#2
  absent : IsaWitness.Std.featureAt s.regs .FEAT_NV2 = false ∧ IsaWitness.Std.featureAt s.regs .FEAT_GCS = false ∧
    IsaWitness.Std.featureAt s.regs .FEAT_PMUv3_ICNTR = false
  ls64 : IsaWitness.Std.featureAt (seeReset s).regs .FEAT_LS64 = false
  tlb : ArmFull.Register.__tlb_enabled.get s.regs = false
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
