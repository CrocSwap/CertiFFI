/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Dispatch
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Effects
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Interrupt
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Stop
public import IsaWitness.Chip.Interface.SveV1.BI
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

open Leak.TypedMem
open Exception.SvcDecode

theorem loadCycleBI {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (start : TransferStart (loadKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    LoadEffectsBI s t w ∧ (t.regs.PSTATE.EL = EL0 → cycleA64Word s = some w) := by
  obtain ⟨c, acc, H⟩ := start.fetch
  obtain ⟨_, ok, _, path⟩ := sveCycleFacts real H start.matched start.aligned start.view
    (loadKey true) start.hit
  rw [run] at ok
  cases ok
  rcases path with ⟨_, req, _, poll⟩ | ⟨seen, drawn, f, x, reach, _, _, exit⟩
  · obtain ⟨nil, ne, bank⟩ := loadInterrupt H start.matched poll
    exact ⟨.inr ⟨.inl nil, ne, bank⟩, fun level => (ne level).elim⟩
  refine ⟨?_, fun _ => seen⟩
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  have stop (bad : ByteStopL {x with regs := Register.SEE.set (loadKey true).desc.see x.regs}
      ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) : LoadEffectsBI s t w := by
    obtain ⟨nil, ne, bank⟩ := byteStopEffects H start.matched start.host start.aligned
      start.view reach bad exit
    exact .inr ⟨.inl nil, ne, bank⟩
  rcases loadDispatchBI (real := real) (reachedMatch H start.matched reach).1 ram mem inv
      ((reachedReady H reach).1 _) start.hit with bad | ⟨_, u, frame, result⟩
  · exact stop bad
  exact (loadEffectsBI start H reach exit ram mem inv frame result).elim stop id

theorem loadFactsBI : LoadFactsBI dataVATraceV3 := by
  constructor
  · intro real inst s t w start run level
    obtain ⟨path, word⟩ := loadCycleBI start run
    rcases path with ⟨_, rows, zero⟩ | ⟨_, ne, _⟩
    · exact ⟨word level, rows, zero⟩
    · exact (ne level).elim
  · intro real inst s t w start run ne
    rcases (loadCycleBI start run).1 with ⟨level, _⟩ | ⟨_, _, bank⟩
    · exact (ne level).elim
    · exact bank

theorem loadTraceFactsBI : LoadTraceFactsBI dataVATraceV3 := by
  constructor
  intro real inst s t w start run ne
  rcases (loadCycleBI start run).1 with ⟨level, _⟩ | ⟨fault, _⟩
  · exact (ne level).elim
  · exact fault

end CertiFFI.Card.Rules.Std.SveV1
