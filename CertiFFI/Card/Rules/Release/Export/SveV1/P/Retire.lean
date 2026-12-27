/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveControls
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import IsaWitness.Cycle.Export.SveV1.V.Prefix
public import IsaWitness.Release.Export.UserSveInterrupt
public import IsaWitness.Release.Export.SvePreempt
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.SveRegisterCycleLog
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

open IsaWitness.Std.SveV1 (preempted reachedRegister registerAtReach registerControls registerCycle releaseSuffix)
open IsaWitness.Std.SveV1.RegisterExit (normal taken undef)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.RegisterExit
open IsaWitness.Std.SveV1.SelectedRelease
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem registerRetired (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        CycleExecReady u ∧ retireEvent u = .ok () v ∧ userEnd v = .ok () t := by
  obtain ⟨y, ran, _, path⟩ := registerCycle (real := real) H matched aligned view key hit
  rw [ok] at ran
  cases ran
  rcases path with ⟨absent, _⟩ | ⟨seen, drawn, f, x, reach, _⟩
  · exact ((preempted H matched aligned view ok absent).1 user).elim
  have post := (registerAtReach (real := real) H matched reach key hit).toRegisterRelease
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  obtain ⟨z, _, result, iff⟩ := releaseSuffix drawn phase cfg post
  have top := topOfOutcome reach H.ready.cfg.debugOff result
  rw [ok] at top
  cases top
  obtain ⟨u, decode⟩ := iff.mp user
  rcases result with ⟨a, v, run, pmu, done⟩ | ⟨_, _, err, _⟩
  · rw [decode] at run
    cases run
    obtain ⟨ready, _, enc, mt⟩ := reachedRegister H reach matched
    obtain ⟨pc, branch, a64⟩ := registerControls key hit (ready k) phase enc mt decode
    obtain ⟨initial, clear⟩ := reachedPc H reach
    cases post.outcome with
    | normal _ eq live =>
      rw [decode] at eq
      cases eq
      refine ⟨seen, ?_, drawn, f, x, u, v, reach, decode, live, pmu, done⟩
      rw [retiredPc live (a64.trans enc) (branch.trans clear) pmu done, pc, initial]
    | undef _ eq _ | taken _ eq _ => rw [decode] at eq; cases eq
  · rw [decode] at err
    cases err

end CertiFFI.Card.Rules.Std.SveV1
