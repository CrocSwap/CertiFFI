/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.FormInventory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical

/-- The canonical instruction inventory used by each segment. -/
abbrev invF := IsaWitness.Release.Export.FormInventory.fullInventory

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
