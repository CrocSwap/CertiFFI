/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.EntryA64
public import IsaWitness.Release.Export.EntryA64End
public import IsaWitness.Release.Export.BtypeNextCycle

public section
namespace CertiFFI.Card.Bridge.Release.EntryPhases
export _root_.IsaWitness.Release.Export.EntryA64
  (initialized afterRetire afterEarlyEnd retireInput earlyInput)
export _root_.IsaWitness.Release.Export.BtypeNextCycle
  (userEnd_ok_btypeNext instructionExecute_ok_btypeNext)
end CertiFFI.Card.Bridge.Release.EntryPhases
