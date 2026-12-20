/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Restores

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

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

theorem fvKeep (w : Warm a r e s) {p : VA} (hv : iscFv r e.pa e.sp0 p) :
    ¬ TagClosed (reserve a e) p := by
  apply keepByte w
  rcases hv.2 with ⟨x,hx,inside⟩|input|stack
  · simp only [protectedImage,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨(Seal.addr r Facts.load0Vaddr,Facts.load0Filesz),by simp [iscKept],inside⟩
    · exact ⟨(Seal.addr r Facts.load1Vaddr,Facts.load1Filesz),by simp [iscKept],inside⟩
    · exact ⟨(Seal.addr r Facts.load2Vaddr,Facts.load2Memsz),by simp [iscKept],inside⟩
    · exact ⟨(Seal.addr r Facts.dataSlot,8),by simp [IscRt.words],inside⟩
  · exact ⟨(e.pa,72),by simp [IscRt.words],input⟩
  · refine ⟨(e.sp0,r.stackHi.toNat - e.sp0.toNat),by simp [iscKept],
      (p - e.sp0).toNat,?_,?_⟩
    · change _ < r.stackHi.toNat - e.sp0.toNat
      rw [BitVec.toNat_sub]; omega
    · simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rw [BitVec.add_comm,BitVec.sub_add_cancel]

theorem frameOfRun {n : Nat} (w : Warm a r e s)
    (run : (caller xi).Run (reserve a e) n s t)
    (regs : CertiFFI.Card.PreservedV1 (userSide s) (userSide t)) :
    CertiFFI.Card.CardFrame r.os.space (iscFv r e.pa e.sp0) (fun _ => False) iscDepth
      k (userSide s) k (userSide t) := by
  refine ⟨regs,?_⟩
  intro p hp _ _
  change (userMem t p <|> k.stored p) = (userMem s p <|> k.stored p)
  rw [show userMem t p = userMem s p from run.frame p hp.1 (fvKeep w hp)]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
