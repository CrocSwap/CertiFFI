/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.AllocOk

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

variable {k : LinuxK}

theorem textCovered (xi : XI r e k s) {off : VA} {n : Nat}
    (lo : Facts.load1Vaddr ≤ off.toNat) (hi : off.toNat + n ≤ Facts.load1Vaddr + Facts.load1Memsz)
    {q : VA} (h : InFootX (r.base + off) n q) : SignerFootprint r q := by
  obtain ⟨i,hi',rfl⟩ := h
  apply xi.footprint
  have lim : Facts.load1Vaddr + Facts.load1Memsz ≤ Facts.load2Vaddr + Facts.load2Memsz := by decide
  have := xi.image.bound
  refine ⟨lowBit (lowAdd (n := n) ?_ _ hi'),Or.inl ⟨(Facts.load1Vaddr,Facts.load1Memsz),
    by simp [protectedImage],off.toNat - Facts.load1Vaddr + i,?_,?_⟩⟩
  · rw [BitVec.toNat_add];omega
  · change _ < Facts.load1Memsz
    omega
  · change _ = r.base + BitVec.ofNat 64 Facts.load1Vaddr + _
    rw [BitVec.add_assoc r.base (BitVec.ofNat 64 Facts.load1Vaddr),
      ← BitVec.ofNat_add,← Nat.add_assoc,Nat.add_sub_of_le lo,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

theorem allocLink {C : Context} {m : Main.Ent} {v : BitVec 32}
    (xi : XI r e k s) (w : Warm a r e s) (sp : m.sp = e.sp0) (call : AtAlloc C m v t)
    (base : C.base = r.base + isCanonicalOff) : (allocArgs r a t).RetOk := by
  have st := call.sp.trans (congrArg (· - 64#64) sp)
  have lr : (allocArgs r a t).g0[30] = r.base + isCanonicalOff + 104#64 := by
    rw [← base]; exact call.live.2.1
  have lo := xi.entry.1.boundBase
  have al := xi.entry.1.align
  unfold Alloc.Ent.RetOk
  rw [lr]
  refine ⟨?_,?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · rintro ⟨i,hi,eq⟩
    change _ = r.base + Alloc.entryV2 + _ at eq
    rw [BitVec.add_assoc,BitVec.add_assoc] at eq
    rw [BitVec.add_comm r.base,BitVec.add_comm r.base] at eq
    have d := congrArg (fun x => x - r.base) eq
    simp only [BitVec.add_sub_cancel] at d
    have he := congrArg BitVec.toNat d
    change i < 27 at hi
    change (0x1de470#64 + 104#64).toNat = (0x14e1bc#64 + BitVec.ofNat 64 (4 * i)).toNat at he
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at he
    omega
  · intro j hj h
    have safe := textKeep w (off := isCanonicalOff) (n := 228) (by decide) (by decide)
      (104+j) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at safe
    exact safe ⟨_,allocStores st h,rfl⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
