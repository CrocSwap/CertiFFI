/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemSet2D
public import CertiFFI.Card.Execution.Release.Export.WriteActual
public import CertiFFI.Card.Execution.Release.Export.HalfBytes
public import IsaWitness.ModelIface.Arch.Export.UserWriteData

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]


open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Instruction.Syndrome
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

theorem writeExec (a : Access va n acc true)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (inv : ExecInvW W sX s) (data : DataStoreAcc acc)
    (hp : pair = true → n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (hr : AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t) :
    ExecInvW W sX t ∧ t.tags = s.tags := by
  obtain ⟨c,scope⟩ := inScope_of_execInvW' ram inv va acc a.el0 a.release.2.1 a.release.1
    a.release.2.2
  have memory := memPremises_of_execInvW' ram inv mem
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with h | h <;> rw [h] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va nf with
    ⟨alt,pa,attrs,ng,gp,singleton,outcome⟩ | faults
  · have backed := quantityBacked_of_execInvW' ram inv scope.cfg nf a.width hq
    have h := storeSingleData_run aligned pair v scope data memory.lse2 memory.noMTE2
      a.width hp hq ordered (by
        intro selected hmem
        rw [singleton,List.mem_singleton] at hmem
        subst selected
        obtain ⟨ordinary,bound,_⟩ := backed alt (by rw [singleton]; simp) pa attrs ng gp outcome
        exact ⟨pa,attrs,ng,gp,outcome,ordinary,bound⟩)
    obtain ⟨_,u,ok,post⟩ := h
    rw [hr] at ok
    cases ok
    have regs : t.regs = s.regs := by obtain ⟨_,_,_,_,_,_,_,r,_⟩ := post; exact r
    have tags : t.tags = s.tags := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := post
      exact ht
    have ti := pair_inv ram inv.1.1.2.2.2.2.2
      ((inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg) nf data.write
      (fun a' ha pa attrs ng gp ok => page_of_quantity' a.width hq ha ok) post tags
    exact ⟨execInvW_of_sameRegs_takenInv' inv regs ti,tags⟩
  · obtain ⟨u,fault,_⟩ := writeFault_pair_projection inv.1.1 scope data.data aligned faults
      a.width hq memory.lse2 memory.noMTE2 pair v
    rw [hr] at fault
    cases fault

end CertiFFI.Card.Execution.Std.Leak.TypedMem
