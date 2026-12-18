/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.DataVA
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.Cycle.Interface.SveV1.M
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap
public import IsaWitness.ModelIface.Step.Export.InstructionData.TracePrefix

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak

set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts] [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]

def StorePrefix (sX s t : State) (p : BytePlan) (src : Nat → BitVec 8) (ids : List Nat) : Prop :=
  EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = p.rows true ids ∧
  (DescDisjoint sX → El0PAInjOn sX (fun a => a ∈ p.lanes.map p.va) →
    ∀ i ∈ p.lanes, ∀ pa, el0WritePA? sX (p.va i) = some pa →
      t.mem.get? pa = if i ∈ ids then some (src i) else s.mem.get? pa)

def StoreExit (W : Footprint) (sX s : State) (p : BytePlan) (src : Nat → BitVec 8)
    (acc : AccessDescriptor) (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs ∧ StorePrefix sX s t p src p.lanes) ∨
  ∃ done i rest u t, p.lanes = done ++ i :: rest ∧
    res = .error (.User (.Error_ExceptionTaken ())) t ∧
    ExecInvW W sX u ∧ u.regs = s.regs ∧ StorePrefix sX s u p src done ∧
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = p.rows true done ∧
    SveAbortTrace (p.va i) acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false ∧
    ∃ c alt, cfgAt sX (p.va i) = some c ∧
      alt ∈ (translate c (memOf u) (accessOf acc true) (p.va i)).alts ∧
      t.mem = applyUpdate c.ee u.mem alt.update

end CertiFFI.Card.Rules.Std.SveV1
