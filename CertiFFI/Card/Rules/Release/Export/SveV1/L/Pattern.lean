/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Pattern
public import IsaWitness.Release.Export.SveV1.L.PatternDefs
public import IsaWitness.Release.Export.SveV1.L.Frame
public import IsaWitness.Release.Export.SveV1.L.ReadTrace
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import IsaWitness.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import IsaWitness.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.SveRegisterCuts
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

@[expose] public noncomputable section
open IsaWitness.Std.SveV1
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

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Std.Translate Exception.SvcDecode Bytes IsaWitness.Std.Mem
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

theorem loadDestinationBI (r : Regs) (d : Fin 32) (v : BitVec 2048) :
    (SimdReg.updateZ d v r)._Z[d] = v := by
  change (r._Z.set d v)[d.val] = _
  rw [Vector.getElem_set_self]

theorem loadWriteUpdateBI {vl : Nat} (d : Fin 32) (v : BitVec vl)
    (wr : (writeZ d v).run x = .ok () z) :
    ∃ upper, z.regs = SimdReg.updateZ d
      (SimdReg.updatedZValue x.regs._Z[d] v vl upper) x.regs := by
  obtain ⟨_, b, ran, _, _, update⟩ := loadWrite d v x
  cases ran.symm.trans wr
  exact ⟨b, update⟩

end CertiFFI.Card.Rules.Std.SveV1
