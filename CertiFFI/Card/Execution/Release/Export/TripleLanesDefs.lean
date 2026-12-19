/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Arch.Export.InstructionData.StoreStmt

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.LdstKit
open IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false

def LowPage (x : State) (va : BitVec 64) : Prop :=
  ∃ c pa, cfgAt x va = some c ∧
    okResult (translate c (memOf x) Mem.Store.readAccess va) = some (pa, none) ∧
    (∀ i < 8, isMMIO (pa + i) = false ∧ x.mem.get? (pa + i) = some 0#8) ∧
    pa + 8 ≤ 2 ^ 56

def Layout (x : State) : Prop :=
  LowPage x 0xff0#64 ∧ LowPage x 0xff8#64 ∧
  ∃ c, cfgAt x 0x1000#64 = some c ∧
    ∀ a ∈ (translate c (memOf x) Mem.Store.readAccess 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l

structure Access (x : State) (a : AccessDescriptor) : Prop where
  ready : ExecW x x
  back : DataMemoryBacked x
  memory : MemPremises x
  data : DataLoadAcc a
  simd : a.acctype = .AccessType_ASIMD
  scope : ∀ va, ∃ c, InScope x va a c

abbrev sz : StructureSize := ⟨true,.double⟩

end CertiFFI.Card.Execution.Memory.Triple
