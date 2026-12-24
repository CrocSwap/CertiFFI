/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import CertiFFI.Card.Interrupt.Entry.Launch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

/-- The facts of the record that do not depend on the program. The interrupted-run theorems use only these. -/
abbrev LaunchRecord.toLaunch (r : LaunchRecord) : CertiFFI.Card.Interrupt.Entry.Launch :=
  ⟨r.vvar, r.vdso, r.fa, r.main, r.tidOf⟩

instance : CoeOut LaunchRecord CertiFFI.Card.Interrupt.Entry.Launch := ⟨LaunchRecord.toLaunch⟩

end CertiFFI.Programs.Signer.Runtime
end
