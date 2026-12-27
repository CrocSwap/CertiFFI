/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeCarrier
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.RunMT
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMTX
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.HardwareTrace
public import IsaWitness.Std.MemModel.Export.InstructionFacts.OrderConsistent

open IsaWitness.Std.MemModel.Bridge (runEvLocalIdx toLinIdx)
open IsaWitness.Std.MemModel.Bridge (RunTrace)
@[expose] public section
open CertiFFI.Card.Rules.Std.MemModel

open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunStep
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance

open IsaWitness.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1

def wrE (pa : Nat) (b : BitVec 8) (va : Access_variety) (s : Access_strength) :
    Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite pa 1 none (.AK_explicit ⟨va, s⟩) (some b) none
def rdE (pa : Nat) (va : Access_variety) (s : Access_strength) :
    Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨va, s⟩) false
def cyc (log : List Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : _root_.IsaWitness.Std.MemModel.Bridge.HwTrace :=
  { log, mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.cycle (cyc [rdE 0x400 .AV_exclusive .AS_normal] 0),
       .cycle (cyc [wrE 0x400 5 .AV_plain .AS_normal] 0),
       .cycle (cyc [] 0),
       .cycle (cyc [rdE 0x400 .AV_exclusive .AS_normal] 5),
       .cycle (cyc [wrE 0x400 6 .AV_exclusive .AS_normal] 0)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i = 1 then 1 else 0

def e0 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def e1 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨1, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def e3 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def e4 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨4, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

def key : IsaWitness.Std.MemModel.Conformance.RunEv T → Option (Nat × Nat)
  | .init _ => none
  | .step i e => some (i.val, (runEvLocalIdx run i e).val)
def rank : IsaWitness.Std.MemModel.Conformance.RunEv T → Nat
  | .init _ => 0
  | .step i e => (toLinIdx run i e).val + 1

def locOf' : IsaWitness.Std.MemModel.Conformance.RunEv T → Addr
  | .init a => a
  | .step _ _ => 0x400#64

def evW (e : IsaWitness.Std.MemModel.Conformance.RunEv T) : Bool := (IsaWitness.Std.MemModel.Conformance.runBaseEvMT T thr e).isW

def ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv T) where
  ev := IsaWitness.Std.MemModel.Conformance.runBaseEvMT T thr
  po := IsaWitness.Std.MemModel.Conformance.runPoMT T thr
  rf := fun w r => (w = .init 0x400#64 ∧ key r = some (0, 0)) ∨
    (key w = some (1, 0) ∧ key r = some (3, 0))
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf' a = locOf' b ∧ rank a < rank b
  rmw := rUnion (IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.rmw)) (IsaWitness.Std.MemModel.Conformance.runLxsxMT T thr)
  amo := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := rUnion (IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.lxsx))
    (IsaWitness.Std.MemModel.Conformance.runLxsxMT T thr)
  sm := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.sm)
  iicoData := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoData)
  iicoCtrl := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoCtrl)
  iicoOrder := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoOrder)

abbrev ord : Rel (IsaWitness.Std.MemModel.Conformance.RunEv T) := fun a b => rank a < rank b

end CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
