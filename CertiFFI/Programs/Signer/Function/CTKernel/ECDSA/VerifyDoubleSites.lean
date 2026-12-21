/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyMap

/-! Check all branch targets together and use each checked row at its call site. -/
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

def gejDoubleRoutes : List Route :=
  [(9,fieldUnit,CtFeMul.entry),
   (13,fieldUnit,CtFeAdd.entry),
   (16,fieldUnit,CtFeSqr.entry),
   (20,fieldUnit,CtFeMul.entry),
   (24,fieldUnit,CtFeAdd.entry),
   (28,fieldUnit,CtFeAdd.entry),
   (31,fieldUnit,CtFeSqr.entry),
   (35,fieldUnit,CtFeAdd.entry),
   (39,fieldUnit,CtFeAdd.entry),
   (42,fieldUnit,CtFeSqr.entry),
   (46,fieldUnit,CtFeSub.entry),
   (50,fieldUnit,CtFeSub.entry),
   (54,fieldUnit,CtFeSub.entry),
   (58,fieldUnit,CtFeMul.entry),
   (61,fieldUnit,CtFeSqr.entry),
   (65,fieldUnit,CtFeAdd.entry),
   (69,fieldUnit,CtFeAdd.entry),
   (73,fieldUnit,CtFeAdd.entry),
   (77,fieldUnit,CtFeSub.entry)]

theorem gejDoubleRoutesOk : routesOk CtGejDouble.entry CtGejDouble.words gejDoubleRoutes = true := by
  decide +kernel

def gejDoubleSites (p : PointSymbols E root) :
    GejDoubleSites E (root + pointUnit) (fieldPCs (root + fieldUnit)) where
  bl9 := route p.gejDouble p.feMul gejDoubleRoutesOk 9 0 (by decide) rfl (by decide)
  bl13 := route p.gejDouble p.feAdd gejDoubleRoutesOk 13 1 (by decide) rfl (by decide)
  bl16 := route p.gejDouble p.feSqr gejDoubleRoutesOk 16 2 (by decide) rfl (by decide)
  bl20 := route p.gejDouble p.feMul gejDoubleRoutesOk 20 3 (by decide) rfl (by decide)
  bl24 := route p.gejDouble p.feAdd gejDoubleRoutesOk 24 4 (by decide) rfl (by decide)
  bl28 := route p.gejDouble p.feAdd gejDoubleRoutesOk 28 5 (by decide) rfl (by decide)
  bl31 := route p.gejDouble p.feSqr gejDoubleRoutesOk 31 6 (by decide) rfl (by decide)
  bl35 := route p.gejDouble p.feAdd gejDoubleRoutesOk 35 7 (by decide) rfl (by decide)
  bl39 := route p.gejDouble p.feAdd gejDoubleRoutesOk 39 8 (by decide) rfl (by decide)
  bl42 := route p.gejDouble p.feSqr gejDoubleRoutesOk 42 9 (by decide) rfl (by decide)
  bl46 := route p.gejDouble p.feSub gejDoubleRoutesOk 46 10 (by decide) rfl (by decide)
  bl50 := route p.gejDouble p.feSub gejDoubleRoutesOk 50 11 (by decide) rfl (by decide)
  bl54 := route p.gejDouble p.feSub gejDoubleRoutesOk 54 12 (by decide) rfl (by decide)
  bl58 := route p.gejDouble p.feMul gejDoubleRoutesOk 58 13 (by decide) rfl (by decide)
  bl61 := route p.gejDouble p.feSqr gejDoubleRoutesOk 61 14 (by decide) rfl (by decide)
  bl65 := route p.gejDouble p.feAdd gejDoubleRoutesOk 65 15 (by decide) rfl (by decide)
  bl69 := route p.gejDouble p.feAdd gejDoubleRoutesOk 69 16 (by decide) rfl (by decide)
  bl73 := route p.gejDouble p.feAdd gejDoubleRoutesOk 73 17 (by decide) rfl (by decide)
  bl77 := route p.gejDouble p.feSub gejDoubleRoutesOk 77 18 (by decide) rfl (by decide)

def gejToAffineRoutes : List Route :=
  [(7,fieldUnit,CtFeIsZero.entry),
   (11,fieldUnit,CtFeInv.entry),
   (14,fieldUnit,CtFeSqr.entry),
   (18,fieldUnit,CtFeMul.entry),
   (22,fieldUnit,CtFeMul.entry),
   (26,fieldUnit,CtFeMul.entry),
   (28,fieldUnit,CtFeNorm.entry),
   (30,fieldUnit,CtFeNorm.entry)]

theorem gejToAffineRoutesOk : routesOk CtGejToAffine.entry CtGejToAffine.words gejToAffineRoutes = true := by
  decide +kernel

def gejToAffineSites (p : PointSymbols E root) :
    GejToAffineSites E (root + pointUnit) (fieldPCs (root + fieldUnit)) where
  bl7 := route p.gejToAffine p.feIsZero gejToAffineRoutesOk 7 0 (by decide) rfl (by decide)
  bl11 := route p.gejToAffine p.feInv gejToAffineRoutesOk 11 1 (by decide) rfl (by decide)
  bl14 := route p.gejToAffine p.feSqr gejToAffineRoutesOk 14 2 (by decide) rfl (by decide)
  bl18 := route p.gejToAffine p.feMul gejToAffineRoutesOk 18 3 (by decide) rfl (by decide)
  bl22 := route p.gejToAffine p.feMul gejToAffineRoutesOk 22 4 (by decide) rfl (by decide)
  bl26 := route p.gejToAffine p.feMul gejToAffineRoutesOk 26 5 (by decide) rfl (by decide)
  bl28 := route p.gejToAffine p.feNorm gejToAffineRoutesOk 28 6 (by decide) rfl (by decide)
  bl30 := route p.gejToAffine p.feNorm gejToAffineRoutesOk 30 7 (by decide) rfl (by decide)


end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
