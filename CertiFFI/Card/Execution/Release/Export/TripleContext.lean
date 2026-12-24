/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import CertiFFI.Card.Execution.Release.Export.TripleContextDefs
public import CertiFFI.Card.Execution.Release.Export.TripleMemory
public import CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
public import IsaWitness.Release.Export.UserSimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.UserZScope
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes IsaWitness.Cycle.Proof.User.Structure CertiFFI.Card.Execution.Proof.Structure
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.ModelIface.Step.Export.UserZScope IsaWitness.Std.UserView.SeeScope

variable {x s : State} {a : AccessDescriptor}

theorem AtLane.write {u t : State} (e : AtLane x s) (r : u.regs = s.regs)
    (m : u.mem = s.mem) (mt : t.mem = u.mem) {i : Fin 32}
    (w : ∃ b, t.regs = updateZ i b u.regs) : AtLane x t := by
  obtain ⟨v,z,h⟩ := e.regs
  obtain ⟨b,hb⟩ := w
  exact ⟨mt.trans (m.trans e.mem),v,z.set i b,by rw [hb,r,h]; rfl⟩

private def atomNotSEE : Atom → Bool
  | .sysInt .SEE _ => false
  | _ => true

private theorem holds (a : Atom) (ha : a ∈ kernelMaintainedCfgAtoms)
    (v : Int) (z : Vector (BitVec 2048) 32) :
    a.holds (W Register._Z z (W Register.SEE v x)).regs = a.holds x.regs := by
  have h := List.all_eq_true.mp (show kernelMaintainedCfgAtoms.all atomNotSEE = true by decide) a ha
  cases a with
  | sysInt k w =>
    have hne : k ≠ .SEE := by intro e; subst e; simp [atomNotSEE] at h
    change (Atom.sysInt k w).holds {x.regs with bank_Int := RegMap.set x.regs.bank_Int .SEE v} = _
    simp [Atom.holds, RegMap.set, hne]
  | _ => rfl

theorem AtLane.exec (e : AtLane x s) (hx : ExecW x x) : ExecW s s := by
  obtain ⟨v,z,h⟩ := e.regs
  have da : IsaWitness.ModelIface.Step.S3DataAbort.Facts := inferInstance
  have un : IsaWitness.ModelIface.Step.S3Undef.Facts := inferInstance
  have ready : CycleExecReady (W Register.SEE v x) := un.see_ready v hx.1
  have u := ready.1.user
  have phase : CycleExecReady (W Register._Z z (W Register.SEE v x)) :=
    ⟨⟨debugOff_Z z ready.1.off,
      ⟨u.el0,u.aarch64,u.noAArch32Above,u.securityEncoding,u.aa64el0,u.pmuCounters⟩,
      ⟨ready.1.cycle.1,ready.1.cycle.2⟩,ready.1.btt⟩,ready.2⟩
  refine ⟨da.cycleExecReady_sameRegs h phase, ?_, ?_, ?_, fun _ => rfl,
    rfl, fun _ bad => (bad rfl).elim, fun _ _ _ _ _ _ => by simp [DescStep,FlagsOnly],
    fun _ ok => ok⟩
  · rw [h]; exact hx.2.1
  · rw [h]
    have k := hx.2.2.1
    exact ⟨fun a ha => by rw [holds a ha]; exact k.atoms a ha, k.2, k.3, k.4⟩
  · rw [h]; exact hx.2.2.2.1

private theorem agree_control_Z (s : State) (z : Vector (BitVec 2048) 32) :
    Agree ArchFacts.translationControlLocs s.regs (W Register._Z z s).regs := by
  intro l hl
  have hz : ∀ i : Fin 32, Loc.z i ∉ ArchFacts.translationControlLocs := by decide
  have hv : ∀ i : Fin 32, Loc.vlow i ∉ ArchFacts.translationControlLocs := by decide
  have hne : ∀ i, l ≠ .z i ∧ l ≠ .vlow i := fun i =>
    ⟨fun eq => hz i (eq ▸ hl), fun eq => hv i (eq ▸ hl)⟩
  have hcopy : ∀ (l : Loc), (∀ i, l ≠ .z i ∧ l ≠ .vlow i) →
      l.copy s.regs (W Register._Z z s).regs = (W Register._Z z s).regs := by
    intro l' h'
    have eq := LocAlg.copy_self l' (W Register._Z z s).regs
    cases l' with
    | z i => exact ((h' i).1 rfl).elim
    | vlow i => exact ((h' i).2 rfl).elim
    | field f => cases f <;> exact eq
    | _ => exact eq
  exact hcopy l hne

private theorem cfgAt_Z (s : State) (z : Vector (BitVec 2048) 32) (va : BitVec 64) :
    cfgAt (W Register._Z z s) va = cfgAt s va :=
  IsaWitness.Export.C2.cfgAtControlLocal s (W Register._Z z s) va (agree_control_Z s z)


theorem AtLane.scope (e : AtLane x s) {va : BitVec 64} {c : Cfg}
    (sc : InScope x va a c) : InScope s va a c := by
  obtain ⟨v,z,h⟩ := e.regs
  exact IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
    (hMF := inferInstance) (inScope_Z z (cfgAt_Z _ z va) (inScope_See v sc)) h e.mem

theorem AtLane.memory (e : AtLane x s) (hx : ExecW x x) (m : MemPremises x) :
    MemPremises s := by
  obtain ⟨v,z,h⟩ := e.regs
  have ms := memPremises_See v m
  have mz : MemPremises (W Register._Z z (W Register.SEE v x)) :=
    ⟨ms.lse2,ms.noMTE2,(alignmentEnforced_Z _ z).trans ms.noAlignCheck⟩
  exact memPremises_regs mz hx.1.1.user.el0 h

theorem AtLane.little (e : AtLane x s) (hx : ExecW x x) (back : DataMemoryBacked x) :
    runVal (BigEndian .AccessType_ASIMD) s = some false := by
  have f : IsaWitness.ModelIface.Step.S3Straddle.Facts := inferInstance
  have u := (e.exec hx).1.1.user
  have r := hx.1.1.user
  obtain ⟨v,z,h⟩ := e.regs
  refine (f.bigEndian_eq_of_regs _ rfl u.el0 u.aarch64 u.noAArch32Above u.aa64el0
    r.el0 r.aarch64 ?_ ?_ ?_ ?_ ?_).trans (back.littleEndian _)
  all_goals rw [h]; rfl

end CertiFFI.Card.Execution.Memory.Triple
