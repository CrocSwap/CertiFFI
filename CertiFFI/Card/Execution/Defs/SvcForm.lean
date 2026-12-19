/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form

@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

abbrev svcForm : Form := Form.svc_aarch64_instrs_system_exceptions_runtime_svc

end CertiFFI.Card.Execution.Proof.Entry
