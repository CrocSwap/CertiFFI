/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Retire
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishControl
public import CertiFFI.Card.Execution.Release.Export.SveSp
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Leak.TypedMem UserView.CycleExecuteFrames IsaWitness.Std.SimdLength
variable {s f x u z t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {idx : Int}
    {p : BytePlan}

theorem loadRetired {v : State} {d : Fin 32}
    (phase : CycleExecReady z) (pre : Quiet dataVATraceV3 s u)
    (body : EventsPrefix u z) (rows : dataVATraceV3 (eventDelta u z) = p.rows false p.lanes)
    (zero : ∀ i < p.vlBits / 8, i ∉ p.lanes → (z.regs._Z[d]).extractLsb' (8 * i) 8 = 0#8)
    (pmu : retireEvent z = .ok () v) (done : userEnd v = .ok () t) :
    t.regs.PSTATE.EL = EL0 ∧ Observed dataVATraceV3 s t p false p.lanes ∧
    ∀ i < p.vlBits / 8, i ∉ p.lanes →
      ((projRegsSve t).zfull d).extractLsb' (8 * i) 8 = 0#8 := by
  obtain ⟨_, _, bank, _⟩ := retireBanks phase pmu done
  unfold retireEvent at pmu
  obtain ⟨⟨δ, log⟩, eq⟩ := retireEvents pre body phase.1 pmu done
  obtain ⟨_, event, step⟩ := pmu_ready z phase.1 PMU_EVENT_INST_RETIRED
  rw [pmu] at event
  cases event
  obtain ⟨_, level, _⟩ := endControls step.off.speIdle done
  refine ⟨level.trans step.user.el0, ⟨δ, log, ?_⟩, ?_⟩
  · rw [← eventDelta_of_append log, eq, rows]
  · rw [sveViewFacts.vector, bank]
    exact zero

theorem loadControlBI (w : BitVec 32) (ram : DataMemoryBacked u)
    (mem : Mem.Store.MemPremises u) (inv : ExecInvW [] u u) :
    let res := (loadFinish w true (lengthAt u.regs).toNat).run u
    (∃ v, res = .ok () v ∧ CycleExecReady v) ∨
      ∃ v, res = .error (.User (.Error_ExceptionTaken ())) v := by
  rcases loadFinishControl w true ram inv mem with
    ⟨v, _, vec, ok, _, _, regs, _⟩ | ⟨v, _, _, err, _⟩ | ⟨v, same, _, sp⟩
  · exact .inl ⟨v, ok, IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      regs (Finish.vector u inv.1.1.1 _ vec)⟩
  · exact .inr ⟨v, err⟩
  · have regs : v.regs = u.regs := congrArg (·.regs) same
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      regs inv.1.1.1
    obtain ⟨last, fault, _⟩ := spFaultExit live (by rw [regs]; exact inv.1.1.2.1)
    exact .inr ⟨last, sp.trans fault⟩

end CertiFFI.Card.Rules.Std.SveV1
