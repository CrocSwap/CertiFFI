/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeCarrier
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.RunMT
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
namespace CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1

def wrE (pa : Nat) (b : BitVec 8) (s : Access_strength) : Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite pa 1 none (.AK_explicit ⟨.AV_plain, s⟩) (some b) none

def rdE (pa : Nat) (s : Access_strength) : Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨.AV_plain, s⟩) false

def cyc (log : List Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : _root_.IsaWitness.Std.MemModel.Bridge.HwTrace :=
  { log, mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.cycle (cyc [wrE 0x100 1 .AS_normal] 0),
       .cycle (cyc [wrE 0x300 1 .AS_rel_or_acq] 0),
       .cycle (cyc [rdE 0x300 .AS_rel_or_acq] 1),
       .cycle (cyc [rdE 0x100 .AS_normal] 1)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i < 2 then 0 else 1

def ev0 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev1 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨1, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev2 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨2, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev3 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

def key : IsaWitness.Std.MemModel.Conformance.RunEv T → Option (Nat × Nat)
  | .init _ => none
  | .step i e => some (i.val, (runEvLocalIdx run i e).val)
def rank : IsaWitness.Std.MemModel.Conformance.RunEv T → Nat
  | .init _ => 0
  | .step i e => (toLinIdx run i e).val + 1

def locTab : Nat → Addr
  | 0 => 0x100#64 | 1 => 0x300#64 | 2 => 0x300#64 | _ => 0x100#64

def locOf' : IsaWitness.Std.MemModel.Conformance.RunEv T → Addr
  | .init a => a
  | .step i _ => locTab i.val

def evW (e : IsaWitness.Std.MemModel.Conformance.RunEv T) : Bool := (IsaWitness.Std.MemModel.Conformance.runBaseEvMT T thr e).isW

def rfP : List ((Nat × Nat) × (Nat × Nat)) := [((1, 0), (2, 0)), ((0, 0), (3, 0))]

def ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv T) where
  ev := IsaWitness.Std.MemModel.Conformance.runBaseEvMT T thr
  po := IsaWitness.Std.MemModel.Conformance.runPoMT T thr
  rf := fun w r => ∃ p q, key w = some p ∧ key r = some q ∧ (p, q) ∈ rfP
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf' a = locOf' b ∧ rank a < rank b
  rmw := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.rmw)
  amo := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.lxsx)
  sm := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.sm)
  iicoData := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoData)
  iicoCtrl := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoCtrl)
  iicoOrder := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoOrder)

abbrev ord : Rel (IsaWitness.Std.MemModel.Conformance.RunEv T) := fun a b => rank a < rank b

end CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
