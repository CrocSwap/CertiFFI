/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Finish
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWalk
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeWalk

/-! Uninterrupted progress from XI, including both warm-path callee returns. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard

theorem iscProgress : IscProgress :=
  Canonical.Walk.complete Callees.allocProgress Callees.freeObjProgress

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
