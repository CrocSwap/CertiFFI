/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import IsaWitness.Release.Export.UserSveInterrupt
public import CertiFFI.Card.Execution.Release.Export.SvePreempt
public import IsaWitness.Release.Export.UserSveReached
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCycleLog
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
import IsaWitness.Release.Export.UserSveMatched

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem selectedRetire (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧ WordResult (inventory bytePrograms k) w x ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t := by
  obtain ⟨y, ran, _, path⟩ := sveCycleFacts real H matched aligned view k hit
  rw [ok] at ran
  cases ran
  rcases path with ⟨absent, _⟩ | ⟨seen, drawn, f, x, reach, _, word, _⟩
  · exact ((preempted H matched aligned view ok absent).1 user).elim
  obtain ⟨post, controls⟩ := selectedAtReach (real := real) H matched reach hit
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  obtain ⟨z, _, result, iff⟩ := releaseSuffix drawn phase cfg post
  have top := topOfOutcome reach H.ready.cfg.debugOff result
  rw [ok] at top
  cases top
  obtain ⟨u, decode⟩ := iff.mp user
  rcases result with ⟨a, v, run, pmu, done⟩ | ⟨_, _, err, _⟩
  · rw [decode] at run
    cases run
    obtain ⟨pc, branch, enc⟩ := controls u decode
    obtain ⟨initial, clear⟩ := reachedPc H reach
    have a64 := (reachedMatch H matched reach).2
    refine ⟨seen, ?_, drawn, f, x, u, v, reach, word, decode, pmu, done⟩
    cases post.outcome with
    | normal _ eq ready =>
      rw [decode] at eq
      cases eq
      rw [retiredPc ready (enc.trans a64) (branch.trans clear) pmu done, pc, initial]
    | undef _ eq _ | taken _ eq _ => rw [decode] at eq; cases eq
  · rw [decode] at err
    cases err

theorem sveCycleTraceFacts : CycleTraceFacts dataVATraceV3 where
  preempt := by
    intro real inst s t w k start ok absent
    obtain ⟨c, acc, H⟩ := start.fetch
    obtain ⟨⟨δ, log⟩, _, nil⟩ :=
      interruptEvents H start.matched start.aligned start.view ok absent
    exact ⟨δ, log, by rw [← eventDelta_of_append log]; exact nil⟩
  register := fun _ _ _ _ _ _ reg start ok => registerQuiet reg start ok
  retire := by
    intro real inst s t w k start ok user
    obtain ⟨c, acc, H⟩ := start.fetch
    obtain ⟨seen, pc, drawn, f, x, u, v, reach, _, path⟩ :=
      selectedRetire H start.matched start.aligned start.view start.hit ok user
    exact ⟨seen, pc, drawn, f, x, u, v, reach, path⟩

end CertiFFI.Card.Execution.Std.SveV1
