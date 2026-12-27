/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeCarrier
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunBars
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.RunMTBar
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.HardwareTrace
public import IsaWitness.Std.MemModel.Export.InstructionFacts.OrderConsistent

open IsaWitness.Std.MemModel.Bridge (runBars)
open IsaWitness.Std.MemModel.Bridge (RunTrace)
@[expose] public section
open CertiFFI.Card.Rules.Std.MemModel

open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunAgent
open IsaWitness.Std.MemModel.Bridge.RunStep
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.RunEv
open IsaWitness.Std.MemModel.Conformance.RunEvB

namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1

def rdE (pa : Nat) : Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) false
def dmbLd : Sail.ConcurrencyInterfaceV1.Event :=
  .barrier (.Barrier_DMB ⟨.MBReqDomain_InnerShareable, .MBReqTypes_Reads, false⟩)
def cyc (log : List Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : _root_.IsaWitness.Std.MemModel.Bridge.HwTrace :=
  { log, mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.atomic .env [(0x500#64, 1#8)],
       .atomic .env [(0x600#64, 9#8)],
       .atomic .env [(0x500#64, 2#8)],
       .cycle (cyc [rdE 0x500] 2),
       .cycle (cyc [dmbLd] 0),
       .cycle (cyc [rdE 0x600] 9),
       .cycle (cyc [dmbLd] 0),
       .cycle (cyc [rdE 0x500] 2)]⟩

abbrev T := run.toIface
abbrev B := runBars run
def thr : Nat → Nat := fun _ => 0
abbrev E := IsaWitness.Std.MemModel.Conformance.RunEvB T B

def m0 : E := .mem (.step ⟨0, by decide⟩ (⟨0, by decide⟩ : Fin 1))
def m1 : E := .mem (.step ⟨1, by decide⟩ (⟨0, by decide⟩ : Fin 1))
def m2 : E := .mem (.step ⟨2, by decide⟩ (⟨0, by decide⟩ : Fin 1))
def m3 : E := .mem (.step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩)
def b4 : E := .bar ⟨4, by decide⟩ ⟨0, by decide⟩
def m5 : E := .mem (.step ⟨5, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩)
def b6 : E := .bar ⟨6, by decide⟩ ⟨0, by decide⟩
def m7 : E := .mem (.step ⟨7, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩)

def rank (e : E) : Nat :=
  match e.stepIdx with
  | none => 0
  | some i => i + 1

def locTab : Nat → Addr
  | 1 => 0x600#64 | 5 => 0x600#64 | _ => 0x500#64

def locOf : E → Addr
  | .mem (.init a) => a
  | .mem (.step i _) => locTab i.val
  | .bar _ _ => 0#64

def evW (e : E) : Bool := (IsaWitness.Std.MemModel.Conformance.runBaseEvB T thr B e).isW

def ex : CandidateExec E where
  ev := IsaWitness.Std.MemModel.Conformance.runBaseEvB T thr B
  po := IsaWitness.Std.MemModel.Conformance.runPoMTB T thr B
  rf := fun w r => (w = m2 ∧ (r = m3 ∨ r = m7)) ∨ (w = m1 ∧ r = m5)
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf a = locOf b ∧ rank a < rank b
  rmw := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.rmw)
  amo := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.amo)
  lxsx := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.lxsx)
  sm := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.sm)
  iicoData := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.iicoData)
  iicoCtrl := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.iicoCtrl)
  iicoOrder := IsaWitness.Std.MemModel.Conformance.liftCycleRelB T B (fun tr => tr.base.iicoOrder)

abbrev ord : Rel E := fun a b => rank a < rank b

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
