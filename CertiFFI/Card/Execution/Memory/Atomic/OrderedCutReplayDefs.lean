/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.ByteLog

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.ByteLog
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

/-- Read the last committed value, or fall back to the original memory. -/
def replayWrites (old : BitVec 64 → BitVec 8) (wr : List (BitVec 64 × BitVec 8)) (q : BitVec 64) :=
  (lastWrite wr q).getD (old q)

end CertiFFI.Card.Execution.Std.Leak
