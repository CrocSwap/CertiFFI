/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.FinishControl
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Control
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (storePassPrefix)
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

theorem storePassAt {W : Footprint} {sX s t : State}
    {va : Nat → BitVec 64} {ids : List Nat} {src : Nat → BitVec 8} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs := by
  obtain ⟨it, regs, _⟩ := storePassPrefix (va := va) (src := src) kind wr el ns plain ram inv
    memory fold
  exact ⟨it, regs⟩

theorem storePassControl {W : Footprint} {sX s t : State}
    {p : BytePlan} {ids : List Nat} {src : Nat → BitVec 8} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_set (p.va i) 1 acc (src i) u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs := by
  exact storePassAt (va := p.va) kind wr el ns plain ram inv memory fold

end CertiFFI.Card.Rules.Std.SveV1
