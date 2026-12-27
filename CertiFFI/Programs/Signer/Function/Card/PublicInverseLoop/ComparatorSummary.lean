/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVUser
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameDefs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WordsInventory

open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.UserView.Abi
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Direct comparator call. The return address is the live link register.
The two read spans are the object payloads at offsets 8 through 39.
No wrapper effects are included in the result. -/
@[expose] noncomputable def summary (lb : BitVec 64) (img : Image)
    (pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : Summary where
  entry := img.start lb
  words := LessThanBit.words
  Site := LessThanBit.Site a0 a1 a2 a3 b0 b1 b2 b3
  Region := InLine (img.start lb) 35
  Pre := fun s =>
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (img.start lb) pa pb s.regs.gpr[30] lb img (userSide s) ∧
    CardEntryS (img.start lb) pa pb s ∧ s.regs.gpr[30].toNat % 4 = 0
  fuel := fun _ => 35
  Post := fun s t => t.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 ∧ RegFrame s.regs t.regs
  Footprint := fun _ _ => False

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
end
