/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CoupleReadP
public import IsaWitness.Release.Export.UserWalkContract
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false


open IsaWitness.Cycle.Proof.User.Translation

namespace Recovered
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [IsaWitness.ModelIface.Step.S3DcKit.Facts]
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

/-- The full read contract, with readable data separated from walk descriptors.
Neither legacy write-address assumption is used. -/
theorem readFacts : ReadContract ReadDescDisjoint :=
  IsaWitness.Std.Leak.TypedMem.completeRead

variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_doneCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : ReadDescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  ReadContract.memRead_doneCut readFacts hw ha ram mem host wb hR hdis hrun inv

theorem memRead_doneCutV3 {s t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : ReadDescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  ReadContract.memRead_doneCutV3 readFacts hw ha ram mem host wb hR hdis hrun inv

theorem memRead_descCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : ReadDescDisjoint sX)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ ReadDescDisjoint t ∧ MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  ReadContract.memRead_descCut readFacts hw ha ram mem host wb hR hdis hrun inv

theorem coupleReadP {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {pair : Bool} {v u : BitVec (n * 8)} {op : State → Call (BitVec (n * 8))}
    {k : BitVec (n * 8) → Prog} {bytes : Nat → BitVec 8}
    (realOp : op s = .mem (.readP va n acc pair))
    (flatOp : op f = .mem (.readP va n acc pair))
    (ready : ReadReady s va acc n pair) (dis : ReadDescDisjoint sX)
    (inv : ExecInvW W sX s)
    (real : (op s).run s = .ok v t) (flat : H (op f) f = .ok u g)
    (value : u.toNat = FlatLE.leVal bytes va.toNat n)
    (agree : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (bytes (va.toNat + i)))
    (next : ExecInvW W sX t → ReadDescDisjoint t →
      CutCoupled H plainAccsR plainWritesR (k v) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f :=
  ReadContract.coupleReadP readFacts hw ha ram mem host wb
    realOp flatOp ready dis inv real flat value agree next

end Recovered

end CertiFFI.Card.Execution.Std.Leak.TypedMem
