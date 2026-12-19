/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMT
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeMT
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.ObsChainMT
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunMTStruct
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.StxrFail
public section
/-!
# AX-bridge export: concurrency (Lane CO)

Stage C1 (N user threads sharing one candidate execution, `Interface/RunMT`):
* `crossAgentForward_of_blocks`: `BlocksAtBoundariesMT` gives `CrossAgentForward`.
* `obs_chain_cycle_MT`: every cycle of every user thread observes the replay of its log from the
  chained sequential memory `memAt R i`, under `RealizesRunMT` + `Cat.Consistent` +
  `CrossAgentForward`.
* `run_userCycleSCRun_at_memAt_MT`: the Sail-cycle form of the above.

Structure of N-thread realisations (`RunMTStruct`): `poMT_imp`, `poMT_of` (N-thread `po` is
same-agent linear order), `mtxLift` / `mtxLift_realizes` (run-level exclusive pairs removed).
The `MultiPEExec`, DRF-SC and exclusive-pair consumers are in
`IsaWitness.Release.Export.MemModelConcurrency`.

Named OPEN obligation (`StxrFail`): `StxrFailPathNoExplicitWrite`, a failed store-exclusive logs
no explicit write (stated per function on the failure path as `NoExplicitWrite`).
-/
