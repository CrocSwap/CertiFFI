/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWState
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscStoreArm
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

/-- The fetch check: every alternative of the fetch translation at the PC has no update. -/
def fchk : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa =>
    (translate cc IscVarW.byteC (accessOf aa true) 0x48#64).alts.all (fun a => a.update.isNone)
  | _, _ => false

/-- The write check: the 8 bytes at VA `0x140` translate for an EL0 aligned write. -/
def wchk : Option Translate.Cfg → Bool
  | some cc => (List.range 8).all fun i =>
      (okResult (translate cc IscVarW.byteC ⟨false, false, true, true⟩
        (BitVec.ofNat 64 (0x140 + i)))).isSome
  | none => false

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscStoreArm
