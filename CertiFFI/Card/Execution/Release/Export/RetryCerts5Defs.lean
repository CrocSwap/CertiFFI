/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form

@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Card.Execution.Release.Export.RetryCerts5
set_option autoImplicit false

def retryTargets5 : List Form :=
  [ .fmov_advsimd_aarch64_instrs_vector_fp16_movi,
    .pacia_aarch64_instrs_integer_pac_pacia_hint,
    .pacib_aarch64_instrs_integer_pac_pacib_hint,
    .xaflag_aarch64_instrs_integer_flags_xaflag,
    .xpac_aarch64_instrs_integer_pac_strip_hint ]

end CertiFFI.Card.Execution.Release.Export.RetryCerts5
