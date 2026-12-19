/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.MappedFrame
public import CertiFFI.Card.Execution.Memory.Atomic.AtomicReplay

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.Instruction.Atomic CertiFFI.Card.Execution.Memory.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak
open StoreLoop TypedMem
open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TypedMem
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config memory)
open IsaWitness.Std.Leak.V3Scope
set_option maxRecDepth 30000

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]



open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start_mem lookup start_get)
private theorem initial_byte : el0ReadByte? start 0#64 = some 0#8 := by
  have cfg : cfgAt start 0#64 = some config := by exact (Option.some_get _).symm
  have ok : okResult (translate config (fun a => (lookup a).getD 0)
      {fetch := false, read := true, write := false, aligned := true} 0#64) =
      some (0x20000, none) := by
    have checked : (match okResult (translate config (fun a => (lookup a).getD 0)
        {fetch := false, read := true, write := false, aligned := true} 0#64) with
        | some (pa, none) => pa == 0x20000
        | _ => false) = true := by decide +kernel
    split at checked
    · rename_i pa eq
      rw [eq, beq_iff_eq.mp checked]
    · cases checked
  unfold el0ReadByte?
  rw [cfg, start_mem]
  simp only [bind, Option.bind, ok, applyUpdate, start_get]
  decide +kernel

theorem cas_coupled_sat (f : State) (init : imageByte f 0#64 = 0#8) :
    ∃ (s t g : State) (acc : AccessDescriptor), acc.modop = .MemAtomicOp_CAS ∧
      el0ReadByte? s 0#64 = some (imageByte f 0#64) ∧
      (Mem.Call.atomic 0#64 0#8 2#8 acc).run s = .ok 0#8 t ∧
      atomicHandler (.mem (.atomic 0#64 0#8 2#8 acc)) f = .ok 0#8 g ∧
      imageByte g 0#64 = 2#8 ∧
      CutCoupled atomicHandler plainAccsR atomicWritesR
        (.call (fun _ => .mem (.atomic 0#64 0#8 2#8 acc)) (fun _ => .done)) s f := by
  obtain ⟨t,hr,cut,_⟩ := mapped_success
  have before := initial_byte
  let g := atomicImage f [(0#64, 2#8)]
  have h0 : atomicOperand f 0#64 8 = 0#8 := by
    change f.mem.getD 0 0 = 0#8 at init
    simp [atomicOperand, FlatLE.leVal, List.range_succ]
    exact init
  have hf : atomicHandler (.mem (.atomic 0#64 0#8 2#8 mappedCas)) f = .ok 0#8 g := by
    change EStateM.Result.ok (atomicOperand f 0#64 8)
      (atomicImage f (atomicWritesR f.regs (.mem (.atomic 0#64 0#8 2#8 mappedCas))
        (atomicOperand f 0#64 8))) = _
    rw [h0]
    rfl
  refine ⟨start, t, g, mappedCas, rfl, by rw [init, before], hr, hf, ?_, ?_⟩
  · simp [imageByte, g, atomicImage]
  · exact coupleCAS (n := 1) rfl hr hf cut (by rw [CutCoupled]; trivial)

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
