/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptLinks

/-! Code and callees for all twenty attempt calls, from the shared linked image. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.WeierstrassJac FE EC
open CertiFFI.Card Walk.Region
open Linked
set_option autoImplicit false

structure Machine (E : Env) (base sc b fe : BitVec 64) [FieldLaw Fp] where
  code : Code E base
  imports : Imports E base sc
  tests : Tests E base sc
  points : Points E base b fe
  bytes : Serialization E base fe
  arith : Arithmetic E base sc
  add : Addition E base sc
  neg : Negation E base sc
  select : Selection E base sc
  output : OutputSites E base sc

def machine {E : Env} {root : BitVec 64} (t : Linked.Image E root) (s : SymbolsAt E root)
    (hp : Secp.CoprimeP) (hf : Secp.FermatP) :
    @Machine E (root + innerUnit) (root + scalarUnit) (root + V.pointUnit) (root + V.fieldUnit)
      (fpFieldLaw hp) := by
  letI := fpFieldLaw hp
  let points := V.pointImage t.good s.points
  exact ⟨mappedCode t,mappedImports t,mappedTests t s.high,
    mappedPoints t hp hf points,mappedBytes t points s.bytes,
    mappedArithmetic t (V.inverseCode t s.inverse) (V.inverseRet s.inverse),
    mappedAddition t s,mappedNegation t s,mappedSelection t s,mappedOutput t⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
