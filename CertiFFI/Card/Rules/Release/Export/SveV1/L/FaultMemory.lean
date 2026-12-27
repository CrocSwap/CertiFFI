/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.AbortMemory
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Memory
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import IsaWitness.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
import IsaWitness.ModelIface.Step.Export.S3WriteP
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Lanes
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishBanks
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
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

open IsaWitness.Std.SveV1 (reachUpdate)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Std.SveV1.Pattern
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
open Exception.SvcDecode Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

open IsaWitness.ModelIface.Step.SveV1

open IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof.S3V2Surge

open IsaWitness.Std.Translate

theorem loadAbortTraceBI {a : Ld1bBi.Fields} (abort : AbortMemoryBI a x z) :
    ∃ va acc, SveAbortTrace va acc (Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs) z := by
  obtain ⟨v, _, regs, _, _, _, _, _, _, _, _, _, _, _, trace, _⟩ := abort
  rw [regs] at trace
  exact ⟨_, _, trace⟩

theorem loadFaultMemoryBI {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z ex, ReachExec s f x drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z ∧
      t.mem = z.mem ∧ ∃ pa update,
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, update) ∧
      x.mem = applyUpdate c.ee s.mem update ∧
      (t.mem = applyUpdate c.ee s.mem update ∨ ex = .Error_ExceptionTaken () ∧
        ∃ a, Ld1bBi.encode a = w ∧ AbortMemoryBI a x z) := by
  obtain ⟨_, _, _, drawn, f, x, z, ex, reach, err, memory⟩ :=
    IsaWitness.Std.SveV1.Pattern.exceptionFrame (k := .ld1bBi) H matched hit ok obs above
  obtain ⟨pa, update, tr, fetch⟩ := reachUpdate H reach
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  refine ⟨drawn, f, x, z, ex, reach, err, memory, pa, update, tr, fetch, ?_⟩
  rcases (loadErrorMemoryBI hit ((reachedReady H reach).1 _)
    (reachedMatch H matched reach).1 ram mem inv err).2 with ⟨same, _⟩ | fault
  · exact .inl (memory.trans (same.trans fetch))
  · exact .inr fault

end CertiFFI.Card.Rules.Std.SveV1
