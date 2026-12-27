/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Control
public import IsaWitness.Release.Export.SveV1.S.ControlDefs
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Exit
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (storeBytePrefix)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

theorem storeByteControl {W : Footprint} {sX s : State}
    {va : BitVec 64} {acc : AccessDescriptor} (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    (∃ t, Mem_set va 1 acc v s = .ok () t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    ∃ t, Mem_set va 1 acc v s = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false := by
  rcases storeBytePrefix (va := va) v kind wr el ns plain ram inv memory with
    ⟨t, ok, _, kept⟩ | ⟨t, bad, _, rest⟩
  · exact .inl ⟨t, ok, kept⟩
  · exact .inr ⟨t, bad, rest⟩

end CertiFFI.Card.Rules.Std.SveV1
