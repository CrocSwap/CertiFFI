/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.MappedLoadWalk
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak IsaWitness.Std.Leak.TypedMem CertiFFI.Card.Execution.Std.Leak.TypedMem IsaWitness.Std.Leak.V3Scope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Release.Export.MappedLoad
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private def checkByte (i : Nat) : Bool :=
  let r := translate config (fun x => (lookup x).getD 0) (accessOf loadAcc true)
    (BitVec.ofNat 64 i)
  r.reads == [0,4096,8192,12288] &&
    match okResult r with
    | some (a, none) => a == 0x20000 + i
    | _ => false

private theorem checked : ∀ i : Fin 8, checkByte i.val = true := by decide +kernel

theorem byte_cfg (i : Nat) (hi : i < 8) :
    cfgAt start (BitVec.ofNat 64 i) = some config := by
  have bits : ∀ j : Fin 8, (BitVec.ofNat 64 j.val).getLsbD 55 = (0#64).getLsbD 55 :=
    by decide +kernel
  exact (IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange
    (hMF := inferInstance) start 0#64 _ (bits ⟨i,hi⟩)).trans loadScope.cfg

theorem byte_walk (i : Nat) (hi : i < 8) :
    let r := translate config (memOf start) (accessOf loadAcc true) (BitVec.ofNat 64 i)
    r.reads = [0,4096,8192,12288] ∧ okResult r = some (0x20000 + i, none) := by
  have h := checked ⟨i,hi⟩
  dsimp only [checkByte] at h
  rw [start_mem]
  obtain ⟨reads, ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨beq_iff_eq.mp reads, ?_⟩
  split at ok
  · rename_i a e
    exact e.trans (by rw [beq_iff_eq.mp ok])
  · cases ok

theorem load_byte (i : Nat) (hi : i < 8) :
    el0ReadByte? start (0#64 + BitVec.ofNat 64 i) = start.mem.get? (0x20000 + i) := by
  rw [BitVec.zero_add]
  unfold el0ReadByte?
  rw [byte_cfg i hi]
  simp only [bind, Option.bind]
  have h := (byte_walk i hi).2
  change okResult (translate config (memOf start) ⟨false,true,false,true⟩
    (BitVec.ofNat 64 i)) = _ at h
  rw [h]
  have ram : ∀ j : Fin 8, isMMIO (0x20000 + j.val) = false := by decide +kernel
  simp only [ram ⟨i,hi⟩, need, Bool.not_false, ↓reduceIte, applyUpdate]

end CertiFFI.Card.Execution.Release.Export.MappedLoad
