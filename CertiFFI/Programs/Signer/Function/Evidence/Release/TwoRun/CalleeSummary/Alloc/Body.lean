/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationEffects
/-! The four stores at warm indices 19, 20, 22 and 23, in execution order. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary

def bodyMap (m : ByteMap) (pg base next : BitVec 64) (used : BitVec 32)
    (size : BitVec 16) : ByteMap :=
  writeLE (writeLE (writeLE (writeLE m base 8 0#64)
    (pg + 8#64) 8 next) (pg + 16#64) 4 (used + 1#32)) (base + 4#64) 2 size

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
