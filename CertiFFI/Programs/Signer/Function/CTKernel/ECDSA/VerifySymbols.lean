/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyImage
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedWitness

/-! Locate the scalar, point and field symbols used by the verifier. -/
@[expose] public noncomputable section
variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open Linked Gen
open CertiFFI.Programs.Signer.Function.Card.CTKernel

theorem witnessSymbols (a : CtSignArgs) :
    SymbolsAt (imageEnv Load.layout a witnessImage) Load.layout.textBase where
  points := {
    feNorm := (fromSymbol (unit := fieldUnit) Symbols.ctFeNorm (by decide +kernel))
    feCmov := (fromSymbol (unit := fieldUnit) Symbols.ctFeCmov (by decide +kernel))
    feIsZero := (fromSymbol (unit := fieldUnit) Symbols.ctFeIsZero (by decide +kernel))
    feAdd := (fromSymbol (unit := fieldUnit) Symbols.ctFeAdd (by decide +kernel))
    feSub := (fromSymbol (unit := fieldUnit) Symbols.ctFeSub (by decide +kernel))
    feMul := (fromSymbol (unit := fieldUnit) Symbols.ctFeMul (by decide +kernel))
    feSqr := (fromSymbol (unit := fieldUnit) Symbols.ctFeSqr (by decide +kernel))
    feSqrN := (fromSymbol (unit := fieldUnit) Symbols.ctFeSqrN (by decide +kernel))
    feInv := (fromSymbol (unit := fieldUnit) Symbols.ctFeInv (by decide +kernel))
    ecmultGen := (fromSymbol (unit := pointUnit) Symbols.ctEcmultGen (by decide +kernel))
    ecmult := (fromSymbol (unit := pointUnit) Symbols.ctEcmult (by decide +kernel))
    tableSelect := (fromSymbol (unit := pointUnit) Symbols.ctTableSelect (by decide +kernel))
    geCmov := (fromSymbol (unit := pointUnit) Symbols.ctGeCmov (by decide +kernel))
    gejCmov := (fromSymbol (unit := pointUnit) Symbols.ctGejCmov (by decide +kernel))
    gejDouble := (fromSymbol (unit := pointUnit) Symbols.ctGejDouble (by decide +kernel))
    gejAddGe := (fromSymbol (unit := pointUnit) Symbols.ctGejAddGe (by decide +kernel))
    gejAdd := (fromSymbol (unit := pointUnit) Symbols.ctGejAdd (by decide +kernel))
    gejToAffine := (fromSymbol (unit := pointUnit) Symbols.ctGejToAffine (by decide +kernel))
  }
  inverse := {
    inv := (fromSymbol (unit := scalarUnit) Symbols.ctScInv (by decide +kernel))
    sq := (fromSymbol (unit := scalarUnit) Symbols.ctScSqrN (by decide +kernel))
    mul := (fromSymbol (unit := scalarUnit) Symbols.ctScMul (by decide +kernel))
  }
  high := (fromSymbol (unit := scalarUnit) Symbols.ctScIsHigh (by decide +kernel))
  bytes := (fromSymbol (unit := fieldUnit) Symbols.ctFeToBytes (by decide +kernel))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
