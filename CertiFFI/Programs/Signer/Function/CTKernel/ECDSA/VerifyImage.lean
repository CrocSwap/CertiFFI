/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyPointSites
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyAddSites
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyDoubleSites
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyField
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyInverse

/-! Assemble field, point and scalar images and provide the verification machine. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open CertiFFI.Card Walk.OpStep Walk.Region
open IsaWitness.Forms.Impl.Forms
open Linked Gen

variable {E : Env} {root : BitVec 64}

def pointImage (good : E.Safe) (p : PointSymbols E root) :
    PointImage E (root + pointUnit) (root + fieldUnit) where
  fe := fieldImage good p.toFieldSymbols
  codeEcmultGen := covered p.ecmultGen CtEcmultGenBlocks.blockIndices (by decide +kernel)
  retEcmultGen := p.ecmultGen 130 (by decide)
  codeEcmult := covered p.ecmult CtEcmultBlocks.blockIndices (by decide +kernel)
  retEcmult := p.ecmult 101 (by decide)
  codeTableSelect := covered p.tableSelect CtTableSelectBlocks.blockIndices (by decide +kernel)
  retTableSelect := p.tableSelect 40 (by decide)
  codeGeCmov := covered p.geCmov CtGeCmovBlocks.blockIndices (by decide +kernel)
  retGeCmov := p.geCmov 22 (by decide)
  codeGejCmov := covered p.gejCmov CtGejCmovBlocks.blockIndices (by decide +kernel)
  retGejCmov := p.gejCmov 19 (by decide)
  codeGejDouble := covered p.gejDouble CtGejDoubleBlocks.blockIndices (by decide +kernel)
  retGejDouble := p.gejDouble 93 (by decide)
  codeGejAddGe := covered p.gejAddGe CtGejAddGeBlocks.blockIndices (by decide +kernel)
  retGejAddGe := p.gejAddGe 139 (by decide)
  codeGejAdd := covered p.gejAdd CtGejAddBlocks.blockIndices (by decide +kernel)
  retGejAdd := p.gejAdd 151 (by decide)
  codeGejToAffine := covered p.gejToAffine CtGejToAffineBlocks.blockIndices (by decide +kernel)
  retGejToAffine := p.gejToAffine 34 (by decide)
  sitesGen := ecmultGenSites p
  sitesDbl := gejDoubleSites p
  sitesAG := gejAddGeSites p
  sitesEcm := ecmultSites p
  sitesAdd := gejAddSites p
  sitesAffine := gejToAffineSites p
  blTS21 := ecSite p.tableSelect p.geCmov 21 (by decide +kernel)
  blGeC7 := ecSite p.geCmov p.feCmov 7 (by decide +kernel)
  blGeC11 := ecSite p.geCmov p.feCmov 11 (by decide +kernel)
  blGjC7 := ecSite p.gejCmov p.feCmov 7 (by decide +kernel)
  blGjC11 := ecSite p.gejCmov p.feCmov 11 (by decide +kernel)
  blGjC15 := ecSite p.gejCmov p.feCmov 15 (by decide +kernel)

structure SymbolsAt (E : Env) (root : BitVec 64) : Prop where
  points : PointSymbols E root
  inverse : InverseSymbols E root
  high : mapped E root scalarUnit CtScIsHigh.entry CtScIsHigh.count CtScIsHigh.words
  bytes : mapped E root fieldUnit CtFeToBytes.entry CtFeToBytes.count CtFeToBytes.words

def machine (t : Linked.Image E root) (s : SymbolsAt E root)
    (hp : Secp.CoprimeP) (hf : Secp.FermatP) :
    @Machine E (root + innerUnit) (root + scalarUnit) (root + pointUnit) (root + fieldUnit)
      (fpFieldLaw hp) := by
  letI := fpFieldLaw hp
  let points := pointImage t.good s.points
  exact ⟨mappedCode t,mappedTests t s.high,mappedImports t,
    mappedArithmetic t (inverseCode t s.inverse) (inverseRet s.inverse),
    mappedPoints t hp hf points,mappedBytes t points s.bytes⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
