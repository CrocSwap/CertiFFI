/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.View
public import OSWitness.Contract.Effects
/-!
# The ABI view of an OSWitness user side (PHASE-C-ARCH §2, §4; sve-v Q1). Definitions only.

`ofUserSide u`: the registers from `u.regs` (X0-X30, SP_EL0, PC, the low 128 bits of V0-V31, FPCR,
PSTATE.DIT, PSTATE.SSBS), `mem` the EL0 read byte, `readable`/`exec` the EL0 read/execute
permission of the mapping `u.map` gives (false when unmapped). A card states the ABI vocabulary at
`ofUserSide (userSide s)`.
-/
@[expose] public section
namespace CertiFFI.Generic.Abi
open OSWitness.Contract OSWitness.Machine
set_option autoImplicit false

def ofUserSide (u : UserSide) : View where
  pc := u.regs.pc
  sp := u.regs.sp
  gpr := u.regs.gpr
  vlow := u.regs.vlow
  fpcr := u.regs.fpControl
  dit := u.regs.dit
  ssbs := u.regs.ssbs
  mem := u.mem
  readable := fun va => (u.map va).any (·.perms.read)
  exec := fun va => (u.map va).any (·.perms.exec)

end CertiFFI.Generic.Abi
end
