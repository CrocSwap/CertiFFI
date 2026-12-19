/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi
public import OSWitness.Contract.Effects
public import CertiFFI.Card.Rules.Release.Export.AbiProjection
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
/-!
# The EL0 ABI view of a user side (Doug D1743; not spine: a `Standard/V1*` file)

`abiView u`: IsaWitness's ABI vocabulary (`IsaWitness.Std.UserView.Abi.View`) read off an OSWitness
user side: registers from `u.regs` (`fpcr` is `fpControl`), `mem` the EL0 read byte, and
`readable`/`exec` the EL0 read/execute permission of the mapping `u.map` gives (false when
unmapped). A function card states the ABI facts at `abiView (userSide s)`.

The card post keeps memory and mappings (`u'.mem = u.mem`, `u'.map = u.map`): then objects,
readability and the code are kept (`abiView_memAgree`, `abiView_readable_eq`, `abiView_exec_eq`
with the `Laws` congruences), and `Preserved` reads only the registers (`abiView_preserved`).
-/
@[expose] public section
namespace CertiFFI.Card.OS.Standard
open OSWitness.Contract IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- EL0 data accesses are little-endian, as the model decides it: `BigEnd.bigEnd0` is the result
of the model's `BigEndian` at EL0 (for non-NV2 accesses, `BigEndian.Facts.bigEndian_run'`), i.e.
E0E of the SCTLR of the EL0 regime (`sctlr0`: SCTLR_EL2 in the EL2&0 host regime, SCTLR_EL1
otherwise; reviewer-2 HIGH-1, never SCTLR_EL1.E0E directly). The vocabulary's `readLE`/`read64`
read memory little-endian, so a card relating a load's value to them takes this as a premise
(reviewer-2 MED-2). On the pinned kernel it holds by CONFIG_CPU_LITTLE_ENDIAN=y, in whichever
SCTLR the kernel runs under: on GB10 Linux runs at EL2 under VHE (E2H = TGE = 1, so `hostAt`),
and the bit is SCTLR_EL2.E0E (ledger row `OSWitness.Linux.readLE`). -/
def LittleEndianEL0 (s : IsaWitness.Std.State) : Prop :=
  IsaWitness.Std.LdstKit.BigEnd.bigEnd0 s.regs = false

/-- The ABI view of a user side. -/
def abiView (u : UserSide) : View where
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


end CertiFFI.Card.OS.Standard
end
