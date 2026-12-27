/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveLoadReceipt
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

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Execution.Std.SveV1
open Leak IsaWitness.Std.Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

open SimdAccess SimdLength

private theorem writeDone {vl : Nat} (zt : Fin 32) (v : BitVec vl) (m : State)
    [draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [len : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts] :
    ∃ t, (writeZ zt v).run m = .ok () t := by
  let u := BtiStep.bumpsState (lengthSites (streaming m.regs) m.regs) m
  have fr : GateFrame m u := GateFrame.bumps _ _
  have eq : (writeZ zt v).run m = (SimdReg.store zt (fun _ => v) vl).run u := by
    cases hs : streaming m.regs <;>
      simp only [writeZ, testRegs, pr.run_test, hs, ite_true, Bool.false_eq_true,
        ite_false, len.lengthSetup_run, u]
  obtain ⟨zero, choose⟩ := draw.undef_pure .bool trivial (nextLabel 514 u) (bumpState 514 u)
  rw [eq]
  simp only [SimdReg.store, SimdReg.storeWith, pr.run_choose, choose]
  exact ⟨_, rfl⟩

theorem loadReceipt {W : Footprint} {sX s t : State} {p vl : Nat} {acc : AccessDescriptor}
    (mask : BitVec p) (zt : Fin 32) (lanes : Nat) (addr : Int → BitVec 64)
    (data : BitVec 8) (result : BitVec vl)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s)
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ns : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ran : (load mask zt lanes addr acc data result).run s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    ExcTakenDone W sX t := by
  obtain ⟨he, hs, ht⟩ := accFixed_of_execInvW' inv el ns tx
  rcases loadFold mask zt lanes addr acc data result s with
    ⟨m, v, _, ok⟩ | ⟨done, i, e, y, fold, err⟩
  · obtain ⟨_, wr⟩ := writeDone zt v m
    cases ran.symm.trans (ok.trans wr)
  cases ran.symm.trans err
  obtain ⟨u, pre, last⟩ := fold.beforeFault
  have iu : ExecInvW W sX u := by
    clear fold err ran last
    induction done generalizing s with
    | nil => cases pre; exact inv
    | cons j js ih =>
      cases pre with
      | next run rest =>
        obtain ⟨_, run⟩ := run
        dsimp only at run
        rcases loadByteControl (va := addr j) kind he hs ⟨ht, plain⟩ ram inv mem with
          ⟨_, _, ok, iv, regs⟩ | ⟨_, bad, _⟩
        · rw [ok] at run
          cases run
          apply ih <;> first | assumption | exact .inr he | exact .inr hs | exact .inr ht
        · rw [bad] at run
          cases run
  exact loadByteReceipt (va := addr i) kind he hs ⟨ht, plain⟩ ram iu mem hw ha last

end CertiFFI.Card.Execution.Std.SveV1
