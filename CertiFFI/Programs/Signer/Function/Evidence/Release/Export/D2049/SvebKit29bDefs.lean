/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29a

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29b
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6 (fa c0 c0_eq descStep_refl)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29 (leafA mClr ha0 clr_res clr_leaf)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29a (leafA_eq ee0)

/-- The cleared byte. -/
noncomputable def vC : BitVec 8 :=
  CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC 0x3001 &&& ~~~(4#8)

/-- `stS`'s memory map with the fetch leaf's AF bit cleared. -/
noncomputable def memSC : _root_.Std.ExtHashMap Nat (BitVec 8) := stS.mem.insert 0x3001 vC

/-- `stS` with the fetch leaf's AF bit cleared (`leafA_eq`: the leaf is at `0x3000`). -/
noncomputable def sC : State := { stS with mem := memSC }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29b
