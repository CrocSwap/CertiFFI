/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.FoldControl
public import IsaWitness.Forms.Export.SveV1.B
public import IsaWitness.Forms.Export.SveV1.B.Cut
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Control
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Fold
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Mask
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Values
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (loadFoldPrefix)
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

open SimdAccess SimdLength

theorem loadFoldControl {W : Footprint} {sX s u : State}
    {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (data : BitVec 8) (init : BitVec vl)
    (tag : Bool) (seed : AccessDescriptor) (same : u = {s with choiceOcc := u.choiceOcc})
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_LOAD false true tag seed s.regs
    let res := (load mask zt lanes addr acc data init).run u
    (∃ t m v, res = .ok () t ∧ ExecInvW W sX m ∧ m.regs = s.regs ∧
      t.regs = SimdReg.updateZ zt v s.regs ∧ t.mem = m.mem ∧ t.tags = m.tags) ∨
    (∃ t va, ∃ a : AccessDescriptor, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      a.acctype = AccessType.AccessType_SVE ∧ SveAbortTrace va a s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) := by
  rcases loadFoldPrefix mask zt lanes addr data init tag seed same ram inv memory with
    ⟨t, m, v, run, _, rest⟩ | ⟨t, va, a, run, _, rest⟩
  · exact .inl ⟨t, m, v, run, rest⟩
  · exact .inr ⟨t, va, a, run, rest⟩

end CertiFFI.Card.Rules.Std.SveV1
