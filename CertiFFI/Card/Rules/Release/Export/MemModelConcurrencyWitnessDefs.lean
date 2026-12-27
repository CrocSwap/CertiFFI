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
open IsaWitness.Std.MemModel.Bridge.RunAgent
open IsaWitness.Std.MemModel.Bridge.RunStep
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance

open IsaWitness.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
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

/-- `SWPA` on the lock: acquire atomic read (observes 0), then atomic write 1. -/
def swpa : _root_.IsaWitness.Std.MemModel.Bridge.HwTrace :=
  cyc [rdE 0x300 .AV_atomic_rmw .AS_rel_or_acq, wrE 0x300 1 .AV_atomic_rmw .AS_normal] 0

def run : RunTrace :=
  ⟨∅, [.cycle swpa,
       .cycle (cyc [wrE 0x100 1 .AV_plain .AS_normal] 0),
       .atomic .os [(0x200#64, 7#8)],
       .cycle (cyc [rdE 0x200 .AV_plain .AS_normal] 7),
       .cycle (cyc [wrE 0x300 0 .AV_plain .AS_rel_or_acq] 0),
       .cycle (cyc [rdE 0x300 .AV_plain .AS_rel_or_acq] 0),
       .cycle swpa,
       .cycle (cyc [rdE 0x100 .AV_plain .AS_normal] 1),
       .cycle (cyc [rdE 0x200 .AV_plain .AS_normal] 7)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i < 5 then 0 else 1

def ev0r : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev0w : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨1, by decide⟩, rfl⟩
def ev1 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨1, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev2 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨2, by decide⟩ (⟨0, by decide⟩ : Fin 1)
def ev3 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev4 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨4, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev5 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨5, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev6r : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨6, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev6w : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨6, by decide⟩ ⟨.inl ⟨1, by decide⟩, rfl⟩
def ev7 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨7, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev8 : IsaWitness.Std.MemModel.Conformance.RunEv T := .step ⟨8, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

def key : IsaWitness.Std.MemModel.Conformance.RunEv T → Option (Nat × Nat)
  | .init _ => none
  | .step i e => some (i.val, (runEvLocalIdx run i e).val)
def rank : IsaWitness.Std.MemModel.Conformance.RunEv T → Nat
  | .init _ => 0
  | .step i e => (toLinIdx run i e).val + 1

def locTab : Nat → Addr
  | 0 => 0x300#64 | 1 => 0x100#64 | 2 => 0x200#64 | 3 => 0x200#64 | 4 => 0x300#64
  | 5 => 0x300#64 | 6 => 0x300#64 | 7 => 0x100#64 | _ => 0x200#64

def locOf' : IsaWitness.Std.MemModel.Conformance.RunEv T → Addr
  | .init a => a
  | .step i _ => locTab i.val

def evW (e : IsaWitness.Std.MemModel.Conformance.RunEv T) : Bool := (IsaWitness.Std.MemModel.Conformance.runBaseEvMT T thr e).isW

def rfP : List ((Nat × Nat) × (Nat × Nat)) :=
  [((4, 0), (5, 0)), ((4, 0), (6, 0)), ((1, 0), (7, 0)), ((2, 0), (3, 0)), ((2, 0), (8, 0))]

def ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv T) where
  ev := IsaWitness.Std.MemModel.Conformance.runBaseEvMT T thr
  po := IsaWitness.Std.MemModel.Conformance.runPoMT T thr
  rf := fun w r => (w = .init 0x300#64 ∧ key r = some (0, 0)) ∨
    ∃ p q, key w = some p ∧ key r = some q ∧ (p, q) ∈ rfP
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf' a = locOf' b ∧ rank a < rank b
  rmw := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.rmw)
  amo := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.lxsx)
  sm := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.sm)
  iicoData := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoData)
  iicoCtrl := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoCtrl)
  iicoOrder := IsaWitness.Std.MemModel.Conformance.liftCycleRel T (fun tr => tr.base.iicoOrder)

abbrev ord : Rel (IsaWitness.Std.MemModel.Conformance.RunEv T) := fun a b => rank a < rank b

end CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
