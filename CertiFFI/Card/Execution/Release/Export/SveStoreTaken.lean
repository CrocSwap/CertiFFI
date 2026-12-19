/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FinishControl
public import CertiFFI.Card.Execution.Release.Export.SveStoreReceipt
public import IsaWitness.Cycle.Export.S3CallSub
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Control
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Control
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Execution.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

theorem receiptHigher {W : Footprint} {sX t : State} (h : ExcTakenDone W sX t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨_, ⟨el, _, _, _, levels, _, target, _⟩, _⟩ := h
  rw [target]
  rcases levels with rfl | rfl | rfl <;> decide

theorem storeReceipt {W : Footprint} {sX s t : State} {p vl : Nat} {acc : AccessDescriptor}
    (mask : BitVec p) (src : BitVec vl) (w lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ns : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ran : (store mask src w lanes addr acc).run s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    ExcTakenDone W sX t := by
  obtain ⟨he, hs, ht⟩ := accFixed_of_execInvW' inv el ns tx
  rcases storeFold mask src w lanes addr acc s with ⟨_, _, ok⟩ | ⟨done, i, e, y, fold, err⟩
  · cases ran.symm.trans ok
  cases ran.symm.trans err
  obtain ⟨u, pre, last⟩ := fold.beforeFault
  have iu := (storePassPrefix (va := fun i => addr i) (src := fun i => lowByte src w i)
    kind wr he hs ⟨ht, plain⟩ ram inv mem pre).1
  exact storeByteReceipt (va := addr i) (lowByte src w i) kind he hs ⟨ht, plain⟩
    ram iu mem hw ha last

end CertiFFI.Card.Execution.Std.SveV1
