/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Witnesses.CT0Steps

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

/-- PlantGr7 P23 step: takes one public step at `e` (`PC := e + 4`), then
    branches on secret byte `0x2000` (`PC + 4` vs `PC + 8`). -/
def stepThenLeak (e : BitVec 64) (s t : State) : Prop :=
  if s.regs._PC = e then
    t = { s with regs := { s.regs with _PC := e + 4#64 } }
  else stepLeaky s t

/-- PlantGr9 P25 step: at `0x1000` advances PC to `0x1004` (non-RET reaching
    `x30`), at `0x3000` executes a genuine RET to `x30`, elsewhere `stepLeaky`. -/
def stepP25 (s t : State) : Prop :=
  if s.regs._PC = 0x1000#64 then
    t = { s with regs := { s.regs with _PC := 0x1004#64 } }
  else if s.regs._PC = 0x3000#64 then
    t = { s with regs := { s.regs with _PC := s.regs.gpr[30] } }
  else stepLeaky s t

end CertiFFI.Grades.Witnesses
