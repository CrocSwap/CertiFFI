/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebAbiView
public import IsaWitness.Release.Export.AbiProjection
public import IsaWitness.UserView.Interface.Abi
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Translate.View
/-!
# IsaWitness.Release.Export.SvebAbiView

A0 (D1743, additive): the ABI view of a state, `abiView : State → UserView.Abi.View`. Generic: no
program names.

* Registers come from the one EL0 user projection `projRegs` (PC, SP_EL0, X0-X30, V0-V31 low 128,
  FPCR; its completeness over the EL0-visible locations is P5-1's `projLocs` result), plus
  PSTATE.DIT and PSTATE.SSBS. `pc` is `_PC` at EL0 (`abiView_pc`); at EL ≠ 0 it is ELR.
* `mem` is `projMem`, i.e. `el0ReadByte?`: the byte an EL0 data read returns, `none` on a fault.
* `readable va`: an EL0 data read of `va` translates (`el0ReadPA?`). `exec va`: an EL0 fetch of
  `va` translates (`el0FetchPA?`, the model's own fetch walk). Both are translation-only: with
  hardware AF updates off, a page whose leaf has AF = 0 is not readable here (Linux maps it and
  sets AF on the first fault), so ABI claims assume AF = 1 or hardware AF for their pages; and a
  Device page translates (readable) while its `mem` is `none`, so the Abi `Readable` (which also
  asks `mem` isSome) is the stronger of the two.
* `read64`/`readLE` are little-endian by definition: binding them to a load's value needs EL0 data
  little-endian, through the model's own BigEndian query (the regime's E0E), not SCTLR_EL1.E0E.

Lemmas: the projections; `abiView_congr` (equal `projRegs`, DIT, SSBS and EL0 views give equal
views); `read64_of_bytes` (bytes in the view give `read64`).
-/

open IsaWitness.Release.Export.SvebAbiView (abiView)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebAbiView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

theorem abiView_gpr (s : State) (i : Fin 31) : (abiView s).gpr i = s.regs.gpr[i] := rfl

theorem abiView_sp (s : State) : (abiView s).sp = s.regs.SP_EL0 := rfl

theorem abiView_readable (s : State) (va : BitVec 64) :
    (abiView s).readable va = (el0ReadPA? s va).isSome := rfl

end CertiFFI.Card.Rules.Release.Export.SvebAbiView
