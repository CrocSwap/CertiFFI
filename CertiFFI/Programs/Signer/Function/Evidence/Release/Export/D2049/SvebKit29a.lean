/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29

/-!
# `Release.Export.D2049.SvebKit29a`: the code-leaf AF step is real (D2376 3c-1)

Split from `SvebKit29` for rwcheck C4. The walk over `mClr` (the sealed state's memory with the
fetch leaf's AF cleared) succeeds (`clr_ok`), so `SvebKit29.w_fetch_leaf_step` exercises the
successful branch, and the leaf it reaches really has AF clear (`clr_af`), so the descriptor step
`mClr → stS` is not the identity. `leafA_eq` and `ee0` name the leaf address and the endianness.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29a
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6 (fa c0)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29 (leafA mClr)

/-- The fetch over `mClr` succeeds. -/
theorem clr_ok : (okResult (translate c0 mClr fa 0#64)).isSome = true := by decide +kernel

/-- The step is real: the cleared leaf has AF clear. -/
theorem clr_af : (readDesc mClr c0.ee leafA).toNat.testBit 10 = false := by decide +kernel

theorem leafA_eq : leafA = 0x3000 := by decide +kernel

theorem ee0 : c0.ee = false := by decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29a
