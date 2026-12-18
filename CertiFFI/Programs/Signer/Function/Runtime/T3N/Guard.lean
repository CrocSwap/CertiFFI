/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.T3N.Layout
/-!
# `T3N.Guard`: the never-sealed guard's memory facts at launch (D2469 T3, piece N2)

VAs 0 and 8 fault at launch, because L0 slot 0 is empty. So the ABI view has no byte there:
`(abiView (userSide launch)).mem 0 = none`, and the same for 8. The translation faults before the
memory lookup. After `mem : memOf launch = byte`, the fault is decided in the kernel, with no
`ExtHashMap` reduction.
-/
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Programs.Signer.Runtime.T3N
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Every walk of `va` under `c` faults (an EL0 data read). -/
def readFaults (va : BitVec 64) (c : Cfg) : Bool :=
  (okResult (translate c byte
    { fetch := false, read := true, write := false, aligned := true } va)).isNone

private theorem faults08 :
    (cfgAt launch 0#64).all (readFaults 0#64) = true ∧
      (cfgAt launch 8#64).all (readFaults 8#64) = true := by
  decide +kernel

/-- An EL0 data read of `va` is `none` when every configuration's walk faults. -/
theorem read_none (va : BitVec 64) (h : (cfgAt launch va).all (readFaults va) = true) :
    el0ReadByte? launch va = none := by
  unfold el0ReadByte?
  rw [mem]
  cases hc : cfgAt launch va with
  | none => rfl
  | some c =>
    rw [hc] at h
    simp only [Option.all_some, readFaults, Option.isNone_iff_eq_none] at h
    simp [h]

theorem mem0_launch :
    (OSWitness.Standard.abiView (OSWitness.Contract.userSide launch)).mem 0#64 = none := by
  show el0ReadByte? launch 0#64 = none
  exact read_none 0#64 faults08.1

theorem mem8_launch :
    (OSWitness.Standard.abiView (OSWitness.Contract.userSide launch)).mem 8#64 = none := by
  show el0ReadByte? launch 8#64 = none
  exact read_none 8#64 faults08.2

end CertiFFI.Programs.Signer.Runtime.T3N
