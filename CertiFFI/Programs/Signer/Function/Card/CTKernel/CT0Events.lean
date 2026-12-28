/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.NormalEvents
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodePair

/-! Instantiate the decode events while keeping the byte windows and private
    write plans as obligations of each visit. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

theorem memoryEvents : Events :=
  ⟨IsaWitness.Release.TwoRun.StpWord.writeEvents, IsaWitness.Release.TwoRun.StpWord.writeEvents8, IsaWitness.Release.TwoRun.ScalarLoad.readEvents, IsaWitness.Release.TwoRun.ScalarStore.writeEvents⟩

theorem wideReadMode (va : BitVec 64) : ReadMode va :=
  .inr LdpExact.normalEvents

theorem scalarReadMode {va : BitVec 64} {s : State} (w : IsaWitness.Release.TwoRun.ScalarIndex.Read.Window va s) :
    IsaWitness.Release.TwoRun.ScalarIndex.Read.Mode va 4 s :=
  .inr ⟨rfl, ScalarIndex.Read.normalEvents, w⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
