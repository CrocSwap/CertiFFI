/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem storeByteReceipt {W : Footprint} {sX s : State}
    {va : BitVec 64} {acc : AccessDescriptor} (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (hw : WriteFpOK W)
    (ha : sX.regs.PSTATE.nRW = 0#1) {t : State}
    (bad : Mem_set va 1 acc v s = .error (.User (.Error_ExceptionTaken ())) t) :
    ExcTakenDone W sX t := by
  have user := inv.1.1.1.1.user
  have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
  obtain ⟨u, fr, eq⟩ := storeCall s va acc v kind
    ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩
    (bigEndian_false_of_execInvW' ram inv _ nv) (memPremises_of_execInvW' ram inv memory).lse2
  rw [eq] at bad
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram iu
  obtain ⟨ad, m, tr, _, regs, retain, shape, good⟩ := byteWalkPrefix scope kind ram iu u rfl rfl
  have mem := memPremises_of_execInvW' ram iu memory
  rcases storeAlignedLog v kind mem.lse2 mem.noMTE2 iu.1.1.2.1.1.2.1 scope.noSPE
      tr regs (fun ok => (good ok).1) with ⟨_, run, _⟩ | ⟨fail, forward⟩
  · cases bad.symm.trans run
  obtain ⟨sh, access⟩ := shape fail
  have ti := (retain m regs rfl).1.1.1.2.2.2.2.2
  obtain ⟨_, ab, receipt⟩ := excTakenDone_of_dataAbort' hw ha iu va ad.fault regs ti sh
    (by rw [access, kind]; rfl)
  cases bad.symm.trans (forward _ _ ab)
  exact receipt

end CertiFFI.Card.Execution.Std.SveV1
