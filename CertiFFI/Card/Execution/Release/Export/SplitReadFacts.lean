/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultQuantity
public import CertiFFI.Card.Bridge.Release.TwoRun.PairReadScopeAF
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserPairFault
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadCross
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadPair

/-!
# Facts about reads that split into two halves or into bytes

Facts for residency proofs of pair loads (LDP). The IsaWitness imports are
private: a public one carries every deep IsaWitness change into all later modules.
-/

public section
namespace CertiFFI.Card.Execution.Release.Export.SplitReadFacts
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Half of a split read, as a plain division. -/
theorem half_eq (n : Nat) : readHalf n = n / 2 := IsaWitness.Std.Mem.Store.readHalf_eq n

/-- The memory premises depend on the registers only. -/
theorem premises_of_regs {s t : State} (memory : MemPremises s) (el0 : s.regs.PSTATE.EL = 0#2)
    (regs : t.regs = s.regs) : MemPremises t :=
  IsaWitness.Std.Mem.Store.memPremises_regs memory el0 regs

/-- The model's alignment test of a single or pair read, from the plain one. -/
theorem read_alignment {va : BitVec 64} {n : Nat} {pair aligned : Bool}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairWidth : pair = true → n = 8 ∨ n = 16)
    (plain : isAligned va (if pair then n / 2 else n) = aligned) :
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = aligned :=
  IsaWitness.Std.Mem.Store.readAlignment width pairWidth plain

/-- An unordered EL0 data read raises no alignment fault under the memory premises. -/
theorem no_unaligned_fault {s u : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int}
    {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (regs : u.regs = s.regs) :
    Runs (AArch64_UnalignedAccessFaults acc va n) u (fun b u' => b = false ∧ Frame u u') :=
  IsaWitness.Std.Mem.Store.unalignedFaultsL_run scope data unordered memory regs

end CertiFFI.Card.Execution.Release.Export.SplitReadFacts
