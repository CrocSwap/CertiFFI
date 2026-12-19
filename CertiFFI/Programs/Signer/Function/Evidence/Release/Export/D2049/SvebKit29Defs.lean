/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6Defs
public import CertiFFI.Card.Bridge.Release.TwoRun.TablesPres

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6 (fa c0)

/-- The fetch leaf's descriptor address at `stS`, VA `0`. -/
noncomputable def leafA : Nat :=
  ((translate c0 CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC fa 0#64).leaf.map
    (fun x => x.2.1)).getD 0

/-- `stS`'s memory with the fetch leaf's AF bit cleared. -/
noncomputable def mClr (x : Nat) : BitVec 8 :=
  if x = 0x3001 then CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC x &&& ~~~(4#8)
  else CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC x

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29
