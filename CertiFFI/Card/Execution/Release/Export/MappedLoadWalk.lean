/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.L3A.MappedLoadScope
public import IsaWitness.ModelIface.Step.Export.UserLoadSteps
public import IsaWitness.ModelIface.Step.Export.UserEightRead
public import CertiFFI.Card.Execution.Release.Export.ReadSingle
public import CertiFFI.Card.Execution.Release.Export.MappedAtomicWalk
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak IsaWitness.Std.Leak.TypedMem CertiFFI.Card.Execution.Std.Leak.TypedMem IsaWitness.Std.Leak.V3Scope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Release.Export.MappedLoad
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private def wb (alt : Alt) : Bool :=
  match alt.outcome with
  | .ok _ a _ _ => !a.forceNC && a.mairByte == 0xff#8
  | _ => false

private theorem wb_ok :
    (translate config (fun x => (lookup x).getD 0) (accessOf loadAcc true) 0#64).alts.all
      wb = true := by decide +kernel

theorem load_walk (q u : State) (ad : AddressDescriptor)
    (hr : q.regs = start.regs) (hm : q.mem = start.mem)
    (tr : AArch64_TranslateAddress 0#64 loadAcc true 8 q = .ok ad u)
    (good : IsFault ad = false) :
    EventsPrefix q u ∧ dataVATraceV3 (eventDelta q u) = [] ∧
    NormalWB ad.memattrs ∧ isMMIO ad.paddress.address.toNat = false := by
  have scope : InScope q 0#64 loadAcc config :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      (hMF := inferInstance) loadScope hr hm
  have same : memOf q = memOf start := by unfold memOf; rw [hm]
  obtain ⟨alt,ha,evs,frame,log,normal,a,g,p,ok⟩ :=
    Translate.Proof.User.walkAddressWB scope rfl tr good (by
      rw [same, start_mem]
      intro b hb pa attr ng gp e
      have chk := List.all_eq_true.mp wb_ok b hb
      unfold wb at chk
      rw [e] at chk
      have hh : attr.forceNC = false ∧ attr.mairByte = 0xff#8 := by simpa using chk
      exact ⟨hh.1,.inr (by rw [hh.2]; decide)⟩)
  rw [same] at ha log
  obtain ⟨⟨_,_,_,addr⟩,_⟩ := load_leaf ha
  have pa := (Outcome.ok.inj (ok.symm.trans addr)).1
  obtain ⟨pref,events⟩ := walkEventsOfRegs mapped_controls hr loadScope.el0 tr
  refine ⟨pref,Sve.quiet events ?_,normal,by rw [pa]; decide +kernel⟩
  rw [eventDelta_of_append frame]
  rintro _ he x n v k tag rfl
  exact (loadScope.descMem x (read_in_walk ha log he) 0 (by decide)).2.1

end CertiFFI.Card.Execution.Release.Export.MappedLoad
