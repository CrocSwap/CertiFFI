/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
public import IsaWitness.Release.Export.TwoRunDataBackedFrame

/-!
# [X] `Release.Export.CT0LdpHcall`: the `LDP` rule's `hcall` from the word's own state (D2122 E3)

* `ldp_hcall_of_ready` (`Release.TwoRun.LdpHcallReady`): `ldpWord_spair`'s `hcall` from the pair's
  `LdpScope`, data-memory backing, read/descriptor separation and 16 EL0-readable bytes on normal
  leaves at the `LDP` word's start state (all draw-occurrence stable); with
  `machineScope_of_inScope` and `inScope_of_ldpScope`.
* `DataMemoryBacked` frames: `dataMemoryBacked_seeSet`, `_sameRegs`, `_writeX64`, `_leafUpdate`,
  `_of_cfg_mem`, and `littleEndian_of_eqs` (`Release.TwoRun.DataBackedFrame`).
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.DataBackedFrame (dataMemoryBacked_leafUpdate dataMemoryBacked_of_cfg_mem dataMemoryBacked_sameRegs dataMemoryBacked_writeX64 littleEndian_of_eqs)
open IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet inScope_of_ldpScope machineScope_of_inScope)
public section
open IsaWitness.Release.TwoRun.DataBackedFrame
open CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
export CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady (ldp_hcall_of_ready)
export IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet machineScope_of_inScope inScope_of_ldpScope)
export IsaWitness.Release.TwoRun.DataBackedFrame (littleEndian_of_eqs dataMemoryBacked_of_cfg_mem dataMemoryBacked_sameRegs dataMemoryBacked_writeX64 dataMemoryBacked_leafUpdate)
