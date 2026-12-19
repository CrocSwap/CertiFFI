/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.CallEvents
public import CertiFFI.Card.Rules.Release.Export.CallView
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2
/-!
# The callee-contract step instance over OSWitness (runtime-premise plan §2-§3, S1.2; not spine)

The concrete step relation, projection, content and `Terminal` at which the generic callee
contracts (`CertiFFI.Card.Rules.Std.Cycle.Call.SatisfiesW`, interface v2) are instantiated for the Join
(D4: generic in the step, instantiated at OSWitness's own-step relation, user cycles plus syscall
returns).
* `CallSt K`: a running thread state `(k, s)` (kernel state, model state), or `ended c`, the run
  ended by a NARROWED terminal event of cause `c`.
* `EndCause`: exit/exit_group (an `.exited` outcome), a seccomp kill (SVC entry, seccomp decision
  `killThread`/`killProcess`), or an external kill (A-F9). NOT a fatal signal caused by the thread's
  own instruction (SEGV/BUS/ILL from a fault, reviewer-3 MED): such an event has NO `CallStep`
  successor: a run that faults inside a callee stops there, neither returned nor `Terminal`. The
  v2 contracts are partial correctness, so they promise nothing for it; the run produces nothing
  after the fault, which the whole-program claim must allow (or exclude by a card fact).
* `CallStep O real D tid`: an OSWitness `OwnStep` between running states, or, from a running state,
  environment steps then an exception entry whose kernel event ends the run with a narrowed cause.
  The v2 contracts are partial correctness (SAFETY only; Doug, reviewer-3 R5 option (iv)), so no
  own/environment split is needed here.
* `Terminal`: `ended`. ABSORBING by construction (`callStep_terminal_absorbing`), as
  `SatisfiesSafeW` requires (reviewer-2 MED on S1.4; surge's S1 carry-over).
* `callProj O`: `CertiFFI.Card.Rules.Release.Export.CallView.callView s` with `.mem` replaced by the CONTENT
  `O.space.content k (userSide s)` (burn-3 R5: the frame, `Rep` and the posts read content, not
  residency), and `writable` the EL0 write permission of the user mapping (v2, reviewer-3 R3).
  `callContent O`: the same content. Since `.mem` is content, `blTarget` also reads content and
  ignores permissions: a `BL` on an execute-only page is recognised (harmless; reviewer-3 N2).
-/
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.Standard.Call
open OSWitness.Standard.Call
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
open CertiFFI.Card.Rules.Std.Cycle.Call
set_option autoImplicit false

variable (O : OSContract)

/-- The call view of an ended run: all zero, nothing readable. Never read by a contract: every
contract clause is cut at `Terminal`. -/
def endedView : CallViewW where
  pc := 0
  sp := 0
  gpr := fun _ => 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  mem := fun _ => none
  readable := fun _ => false
  exec := fun _ => false
  tpidr := 0
  writable := fun _ => false

/-- The content of a running state: `space.content`, resident or stored (burn-3 R5). -/
def callContent : CallSt O.K → VA → Option (BitVec 8)
  | .running k s => O.space.content k (userSide s)
  | .ended _ => fun _ => none

/-- The call view: the model state's call view with `.mem` the content, and the EL0 write
permission of the user mapping. -/
def callProj : CallSt O.K → CallViewW
  | .running k s =>
    { toCallView :=
        { CertiFFI.Card.Rules.Release.Export.CallView.callView s with
          mem := O.space.content k (userSide s) }
      writable := fun va => ((userSide s).map va).any (·.perms.write) }
  | .ended _ => endedView

end CertiFFI.Card.OS.Standard.Call
end
