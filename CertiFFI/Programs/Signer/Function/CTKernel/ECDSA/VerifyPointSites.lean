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

def ecmultGenRoutes : List Route :=
  [(18,pointUnit,CtGejDouble.entry),
   (21,pointUnit,CtGejDouble.entry),
   (24,pointUnit,CtGejDouble.entry),
   (27,pointUnit,CtGejDouble.entry),
   (31,pointUnit,CtTableSelect.entry),
   (35,pointUnit,CtGejAddGe.entry),
   (43,pointUnit,CtGejDouble.entry),
   (46,pointUnit,CtGejDouble.entry),
   (49,pointUnit,CtGejDouble.entry),
   (52,pointUnit,CtGejDouble.entry),
   (56,pointUnit,CtTableSelect.entry),
   (60,pointUnit,CtGejAddGe.entry),
   (68,pointUnit,CtGejDouble.entry),
   (71,pointUnit,CtGejDouble.entry),
   (74,pointUnit,CtGejDouble.entry),
   (77,pointUnit,CtGejDouble.entry),
   (81,pointUnit,CtTableSelect.entry),
   (85,pointUnit,CtGejAddGe.entry),
   (93,pointUnit,CtGejDouble.entry),
   (96,pointUnit,CtGejDouble.entry),
   (99,pointUnit,CtGejDouble.entry),
   (102,pointUnit,CtGejDouble.entry),
   (106,pointUnit,CtTableSelect.entry),
   (110,pointUnit,CtGejAddGe.entry)]

theorem ecmultGenRoutesOk : routesOk CtEcmultGen.entry CtEcmultGen.words ecmultGenRoutes = true := by
  decide +kernel

def ecmultGenSites (p : PointSymbols E root) :
    EcmultGenSites E (root + pointUnit)
      (CtGejDoubleBlocks.pcAt (root + pointUnit) 0)
      (CtTableSelectBlocks.pcAt (root + pointUnit) 0)
      (CtGejAddGeBlocks.pcAt (root + pointUnit) 0) where
  bl18 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 18 0 (by decide) rfl (by decide)
  bl21 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 21 1 (by decide) rfl (by decide)
  bl24 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 24 2 (by decide) rfl (by decide)
  bl27 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 27 3 (by decide) rfl (by decide)
  bl31 := route p.ecmultGen p.tableSelect ecmultGenRoutesOk 31 4 (by decide) rfl (by decide)
  bl35 := route p.ecmultGen p.gejAddGe ecmultGenRoutesOk 35 5 (by decide) rfl (by decide)
  bl43 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 43 6 (by decide) rfl (by decide)
  bl46 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 46 7 (by decide) rfl (by decide)
  bl49 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 49 8 (by decide) rfl (by decide)
  bl52 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 52 9 (by decide) rfl (by decide)
  bl56 := route p.ecmultGen p.tableSelect ecmultGenRoutesOk 56 10 (by decide) rfl (by decide)
  bl60 := route p.ecmultGen p.gejAddGe ecmultGenRoutesOk 60 11 (by decide) rfl (by decide)
  bl68 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 68 12 (by decide) rfl (by decide)
  bl71 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 71 13 (by decide) rfl (by decide)
  bl74 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 74 14 (by decide) rfl (by decide)
  bl77 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 77 15 (by decide) rfl (by decide)
  bl81 := route p.ecmultGen p.tableSelect ecmultGenRoutesOk 81 16 (by decide) rfl (by decide)
  bl85 := route p.ecmultGen p.gejAddGe ecmultGenRoutesOk 85 17 (by decide) rfl (by decide)
  bl93 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 93 18 (by decide) rfl (by decide)
  bl96 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 96 19 (by decide) rfl (by decide)
  bl99 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 99 20 (by decide) rfl (by decide)
  bl102 := route p.ecmultGen p.gejDouble ecmultGenRoutesOk 102 21 (by decide) rfl (by decide)
  bl106 := route p.ecmultGen p.tableSelect ecmultGenRoutesOk 106 22 (by decide) rfl (by decide)
  bl110 := route p.ecmultGen p.gejAddGe ecmultGenRoutesOk 110 23 (by decide) rfl (by decide)

def ecmultRoutes : List Route :=
  [(20,pointUnit,CtGejDouble.entry),
   (25,pointUnit,CtGejAddGe.entry),
   (29,pointUnit,CtGejCmov.entry),
   (37,pointUnit,CtGejDouble.entry),
   (42,pointUnit,CtGejAddGe.entry),
   (46,pointUnit,CtGejCmov.entry),
   (54,pointUnit,CtGejDouble.entry),
   (59,pointUnit,CtGejAddGe.entry),
   (63,pointUnit,CtGejCmov.entry),
   (71,pointUnit,CtGejDouble.entry),
   (76,pointUnit,CtGejAddGe.entry),
   (80,pointUnit,CtGejCmov.entry)]

theorem ecmultRoutesOk : routesOk CtEcmult.entry CtEcmult.words ecmultRoutes = true := by
  decide +kernel

def ecmultSites (p : PointSymbols E root) :
    EcmultSites E (root + pointUnit)
      (CtGejDoubleBlocks.pcAt (root + pointUnit) 0)
      (CtGejAddGeBlocks.pcAt (root + pointUnit) 0)
      (CtGejCmovBlocks.pcAt (root + pointUnit) 0) where
  bl20 := route p.ecmult p.gejDouble ecmultRoutesOk 20 0 (by decide) rfl (by decide)
  bl25 := route p.ecmult p.gejAddGe ecmultRoutesOk 25 1 (by decide) rfl (by decide)
  bl29 := route p.ecmult p.gejCmov ecmultRoutesOk 29 2 (by decide) rfl (by decide)
  bl37 := route p.ecmult p.gejDouble ecmultRoutesOk 37 3 (by decide) rfl (by decide)
  bl42 := route p.ecmult p.gejAddGe ecmultRoutesOk 42 4 (by decide) rfl (by decide)
  bl46 := route p.ecmult p.gejCmov ecmultRoutesOk 46 5 (by decide) rfl (by decide)
  bl54 := route p.ecmult p.gejDouble ecmultRoutesOk 54 6 (by decide) rfl (by decide)
  bl59 := route p.ecmult p.gejAddGe ecmultRoutesOk 59 7 (by decide) rfl (by decide)
  bl63 := route p.ecmult p.gejCmov ecmultRoutesOk 63 8 (by decide) rfl (by decide)
  bl71 := route p.ecmult p.gejDouble ecmultRoutesOk 71 9 (by decide) rfl (by decide)
  bl76 := route p.ecmult p.gejAddGe ecmultRoutesOk 76 10 (by decide) rfl (by decide)
  bl80 := route p.ecmult p.gejCmov ecmultRoutesOk 80 11 (by decide) rfl (by decide)


end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
