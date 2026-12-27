/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReadFlag
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.TwoRunCallNodes IsaWitness.Release.Export.TwoRunCallProfile
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {s t : State} {v : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

/-- One lane of a bytewise access. Keep the actual flag in the abort
witness, and normalize it only on the successful path. -/
theorem byteNode (ctl : Controls s c) (sc : InScope s v acc c) (gpr : acc.acctype = .AccessType_GPR)
    (lr : DataLoadAcc acc) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (backed : ReadBackedAt s v 1) (flag : Bool) :
    (∃ x t, AArch64_MemSingle_read v 1 acc flag s = .ok x t ∧
      ReadPost s (translate c (memOf s) (accessOf acc true) v) c.ee 1 x t) ∨
    (∃ t, AArch64_MemSingle_read v 1 acc flag s = .error (.User (.Error_ExceptionTaken ())) t ∧
      AbortedAt s c acc flag v t) := by
  have q : inQuantity16 v 1 :=
    IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide) (by simp [isAligned]; omega)
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have nf : (accessOf acc flag).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases IsaWitness.Std.Translate.Proof.dataTranslation_cases c (memOf s) (accessOf acc flag) v nf with
    ⟨alt,pa,attrs,ng,gp,one,ok⟩ | faults
  · have ram := loadLanesAt sc.cfg q (by decide) (by decide) gpr lr backed flag
    have good : ∀ a ∈ (translate c (memOf s) (accessOf acc flag) v).alts,
        ∃ p attrs ng gp, a.outcome = .ok p attrs ng gp ∧
          (∀ i < 1, isMMIO (p + i) = false) ∧ p + 1 ≤ 2 ^ 56 ∧
          ∀ i < 1, ((applyUpdate c.ee s.mem a.update).get? (p + i)).isSome := by
      intro a ha
      rw [one,List.mem_singleton] at ha
      subst a
      obtain ⟨normal,bound,bytes⟩ := ram alt (by simp [one]) pa attrs ng gp ok
      exact ⟨_,_,_,_,ok,normal,bound,fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    obtain ⟨x,t,run,post⟩ :=
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts.readSingleChunk_run
        (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch)
        flag false sc lr ctl.memory (by decide) (by decide) q good (by simp [ord])
    refine .inl ⟨_,t,?_,readPostAligned gpr post⟩
    unfold AArch64_MemSingle_read
    simp only [Functor.map,EStateM.map,run]
    rfl
  · have entry := dataAbort_entry_projection (c := c) (acc := acc) (aligned := flag) (va := v)
      ctl.ready ctl.frame sc.aarch64 data (fun _ _ => rfl)
    obtain ⟨t,err,wit,proj⟩ :=
      IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.memSingleRead_fault_taken_with_terminal
        (fun t => DataAbortWitness s c acc flag v t ∧ AbortUserProjectionReady s c acc flag v t)
        s v 1 acc flag false (by decide) q ctl.memory.lse2 ctl.memory.noMTE2
        (fun cut frame => by
          obtain ⟨ad,u,tr,flt,z,abort,wit,proj⟩ :=
            translateData_fault_taken_with_mem sc (.inl gpr) flag faults entry cut frame
          exact ⟨ad,u,tr,flt,z,abort,wit,proj⟩)
    refine .inr ⟨t,?_,sc,gpr,ctl.ready,ctl.frame,wit,proj⟩
    unfold AArch64_MemSingle_read
    simp only [Functor.map,EStateM.map,err]

end CertiFFI.Card.Interrupt
end
