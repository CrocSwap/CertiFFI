/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FaultMemory
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.SveActualEvents
public import IsaWitness.Release.Export.SveGateClass
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Exception
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames

open IsaWitness.Std.SveV1 (reachUpdate selectedException selectedUndefinedRoute takenIdle)
public section
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1.St1bBi
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

open IsaWitness.Std.SimdLength
variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem storeFaultResult (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z ex, ReachExec s f x drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z ∧
      t.mem = z.mem ∧ ∃ pa update,
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, update) ∧
        x.mem = applyUpdate c.ee s.mem update ∧
        (t.mem = applyUpdate c.ee s.mem update ∨ ex = .Error_ExceptionTaken () ∧
          ∃ a, St1bBi.encode a = w ∧ St1bBi.AbortMemory a x z) := by
  obtain ⟨drawn, f, x, z, reach, paths⟩ :=
    selectedException (k := .st1bBi) H matched hit ok obs above
  obtain ⟨pa, update, tr, frame⟩ := reachUpdate H reach
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  have error : ∃ ex, (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User ex) z ∧ t.mem = z.mem := by
    rcases paths with ⟨bad, handler⟩ | ⟨bad, done⟩
    · obtain ⟨_, _, _, same, _, _, _, receipt, _⟩ :=
        selectedUndefinedRoute (k := .st1bBi) H reach hit matched bad handler
      obtain ⟨_, _, _, _, _, _, _, _, _, kept, _⟩ := receipt
      exact ⟨_, bad, kept.trans same⟩
    · exact ⟨_, bad, (endMemory (takenIdle (k := .st1bBi) H matched reach hit bad) done).1⟩
  obtain ⟨ex, dec, last⟩ := error
  refine ⟨drawn, f, x, z, ex, reach, dec, last, pa, update, tr, frame, ?_⟩
  exact (storeBiAbortMemory (reachedMatch H matched reach).1 ram mem inv
    ((reachedReady H reach).1 _) hit dec).imp_left fun same => last.trans (same.trans frame)

end CertiFFI.Card.Rules.Std.SveV1
