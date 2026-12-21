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

def gejAddRoutes : List Route :=
  [(13,fieldUnit,CtFeSqr.entry),
   (16,fieldUnit,CtFeSqr.entry),
   (20,fieldUnit,CtFeMul.entry),
   (24,fieldUnit,CtFeMul.entry),
   (28,fieldUnit,CtFeMul.entry),
   (32,fieldUnit,CtFeMul.entry),
   (36,fieldUnit,CtFeMul.entry),
   (40,fieldUnit,CtFeMul.entry),
   (44,fieldUnit,CtFeSub.entry),
   (48,fieldUnit,CtFeSub.entry),
   (50,fieldUnit,CtFeIsZero.entry),
   (53,fieldUnit,CtFeIsZero.entry),
   (56,fieldUnit,CtFeIsZero.entry),
   (59,fieldUnit,CtFeIsZero.entry),
   (63,fieldUnit,CtFeSqr.entry),
   (67,fieldUnit,CtFeMul.entry),
   (71,fieldUnit,CtFeMul.entry),
   (75,fieldUnit,CtFeSqr.entry),
   (79,fieldUnit,CtFeSub.entry),
   (83,fieldUnit,CtFeSub.entry),
   (87,fieldUnit,CtFeSub.entry),
   (91,fieldUnit,CtFeSub.entry),
   (95,fieldUnit,CtFeMul.entry),
   (99,fieldUnit,CtFeMul.entry),
   (103,fieldUnit,CtFeSub.entry),
   (107,fieldUnit,CtFeMul.entry),
   (111,fieldUnit,CtFeMul.entry),
   (114,pointUnit,CtGejDouble.entry),
   (123,pointUnit,CtGejCmov.entry),
   (127,pointUnit,CtGejCmov.entry),
   (131,pointUnit,CtGejCmov.entry)]

theorem gejAddRoutesOk : routesOk CtGejAdd.entry CtGejAdd.words gejAddRoutes = true := by
  decide +kernel

def gejAddSites (p : PointSymbols E root) :
    GejAddSites E (root + pointUnit) (fieldPCs (root + fieldUnit))
      (CtGejDoubleBlocks.pcAt (root + pointUnit) 0)
      (CtGejCmovBlocks.pcAt (root + pointUnit) 0) where
  bl13 := route p.gejAdd p.feSqr gejAddRoutesOk 13 0 (by decide) rfl (by decide)
  bl16 := route p.gejAdd p.feSqr gejAddRoutesOk 16 1 (by decide) rfl (by decide)
  bl20 := route p.gejAdd p.feMul gejAddRoutesOk 20 2 (by decide) rfl (by decide)
  bl24 := route p.gejAdd p.feMul gejAddRoutesOk 24 3 (by decide) rfl (by decide)
  bl28 := route p.gejAdd p.feMul gejAddRoutesOk 28 4 (by decide) rfl (by decide)
  bl32 := route p.gejAdd p.feMul gejAddRoutesOk 32 5 (by decide) rfl (by decide)
  bl36 := route p.gejAdd p.feMul gejAddRoutesOk 36 6 (by decide) rfl (by decide)
  bl40 := route p.gejAdd p.feMul gejAddRoutesOk 40 7 (by decide) rfl (by decide)
  bl44 := route p.gejAdd p.feSub gejAddRoutesOk 44 8 (by decide) rfl (by decide)
  bl48 := route p.gejAdd p.feSub gejAddRoutesOk 48 9 (by decide) rfl (by decide)
  bl50 := route p.gejAdd p.feIsZero gejAddRoutesOk 50 10 (by decide) rfl (by decide)
  bl53 := route p.gejAdd p.feIsZero gejAddRoutesOk 53 11 (by decide) rfl (by decide)
  bl56 := route p.gejAdd p.feIsZero gejAddRoutesOk 56 12 (by decide) rfl (by decide)
  bl59 := route p.gejAdd p.feIsZero gejAddRoutesOk 59 13 (by decide) rfl (by decide)
  bl63 := route p.gejAdd p.feSqr gejAddRoutesOk 63 14 (by decide) rfl (by decide)
  bl67 := route p.gejAdd p.feMul gejAddRoutesOk 67 15 (by decide) rfl (by decide)
  bl71 := route p.gejAdd p.feMul gejAddRoutesOk 71 16 (by decide) rfl (by decide)
  bl75 := route p.gejAdd p.feSqr gejAddRoutesOk 75 17 (by decide) rfl (by decide)
  bl79 := route p.gejAdd p.feSub gejAddRoutesOk 79 18 (by decide) rfl (by decide)
  bl83 := route p.gejAdd p.feSub gejAddRoutesOk 83 19 (by decide) rfl (by decide)
  bl87 := route p.gejAdd p.feSub gejAddRoutesOk 87 20 (by decide) rfl (by decide)
  bl91 := route p.gejAdd p.feSub gejAddRoutesOk 91 21 (by decide) rfl (by decide)
  bl95 := route p.gejAdd p.feMul gejAddRoutesOk 95 22 (by decide) rfl (by decide)
  bl99 := route p.gejAdd p.feMul gejAddRoutesOk 99 23 (by decide) rfl (by decide)
  bl103 := route p.gejAdd p.feSub gejAddRoutesOk 103 24 (by decide) rfl (by decide)
  bl107 := route p.gejAdd p.feMul gejAddRoutesOk 107 25 (by decide) rfl (by decide)
  bl111 := route p.gejAdd p.feMul gejAddRoutesOk 111 26 (by decide) rfl (by decide)
  bl114 := route p.gejAdd p.gejDouble gejAddRoutesOk 114 27 (by decide) rfl (by decide)
  bl123 := route p.gejAdd p.gejCmov gejAddRoutesOk 123 28 (by decide) rfl (by decide)
  bl127 := route p.gejAdd p.gejCmov gejAddRoutesOk 127 29 (by decide) rfl (by decide)
  bl131 := route p.gejAdd p.gejCmov gejAddRoutesOk 131 30 (by decide) rfl (by decide)

def gejAddGeRoutes : List Route :=
  [(13,fieldUnit,CtFeSqr.entry),
   (17,fieldUnit,CtFeMul.entry),
   (21,fieldUnit,CtFeMul.entry),
   (25,fieldUnit,CtFeMul.entry),
   (29,fieldUnit,CtFeSub.entry),
   (33,fieldUnit,CtFeSub.entry),
   (35,fieldUnit,CtFeIsZero.entry),
   (40,fieldUnit,CtFeIsZero.entry),
   (43,fieldUnit,CtFeIsZero.entry),
   (47,fieldUnit,CtFeSqr.entry),
   (51,fieldUnit,CtFeMul.entry),
   (55,fieldUnit,CtFeMul.entry),
   (59,fieldUnit,CtFeSqr.entry),
   (63,fieldUnit,CtFeSub.entry),
   (67,fieldUnit,CtFeSub.entry),
   (71,fieldUnit,CtFeSub.entry),
   (75,fieldUnit,CtFeSub.entry),
   (79,fieldUnit,CtFeMul.entry),
   (83,fieldUnit,CtFeMul.entry),
   (87,fieldUnit,CtFeSub.entry),
   (91,fieldUnit,CtFeMul.entry),
   (94,pointUnit,CtGejDouble.entry),
   (101,pointUnit,CtGejCmov.entry),
   (115,pointUnit,CtGejCmov.entry),
   (119,pointUnit,CtGejCmov.entry)]

theorem gejAddGeRoutesOk : routesOk CtGejAddGe.entry CtGejAddGe.words gejAddGeRoutes = true := by
  decide +kernel

def gejAddGeSites (p : PointSymbols E root) :
    GejAddGeSites E (root + pointUnit) (fieldPCs (root + fieldUnit))
      (CtGejDoubleBlocks.pcAt (root + pointUnit) 0)
      (CtGejCmovBlocks.pcAt (root + pointUnit) 0) where
  bl13 := route p.gejAddGe p.feSqr gejAddGeRoutesOk 13 0 (by decide) rfl (by decide)
  bl17 := route p.gejAddGe p.feMul gejAddGeRoutesOk 17 1 (by decide) rfl (by decide)
  bl21 := route p.gejAddGe p.feMul gejAddGeRoutesOk 21 2 (by decide) rfl (by decide)
  bl25 := route p.gejAddGe p.feMul gejAddGeRoutesOk 25 3 (by decide) rfl (by decide)
  bl29 := route p.gejAddGe p.feSub gejAddGeRoutesOk 29 4 (by decide) rfl (by decide)
  bl33 := route p.gejAddGe p.feSub gejAddGeRoutesOk 33 5 (by decide) rfl (by decide)
  bl35 := route p.gejAddGe p.feIsZero gejAddGeRoutesOk 35 6 (by decide) rfl (by decide)
  bl40 := route p.gejAddGe p.feIsZero gejAddGeRoutesOk 40 7 (by decide) rfl (by decide)
  bl43 := route p.gejAddGe p.feIsZero gejAddGeRoutesOk 43 8 (by decide) rfl (by decide)
  bl47 := route p.gejAddGe p.feSqr gejAddGeRoutesOk 47 9 (by decide) rfl (by decide)
  bl51 := route p.gejAddGe p.feMul gejAddGeRoutesOk 51 10 (by decide) rfl (by decide)
  bl55 := route p.gejAddGe p.feMul gejAddGeRoutesOk 55 11 (by decide) rfl (by decide)
  bl59 := route p.gejAddGe p.feSqr gejAddGeRoutesOk 59 12 (by decide) rfl (by decide)
  bl63 := route p.gejAddGe p.feSub gejAddGeRoutesOk 63 13 (by decide) rfl (by decide)
  bl67 := route p.gejAddGe p.feSub gejAddGeRoutesOk 67 14 (by decide) rfl (by decide)
  bl71 := route p.gejAddGe p.feSub gejAddGeRoutesOk 71 15 (by decide) rfl (by decide)
  bl75 := route p.gejAddGe p.feSub gejAddGeRoutesOk 75 16 (by decide) rfl (by decide)
  bl79 := route p.gejAddGe p.feMul gejAddGeRoutesOk 79 17 (by decide) rfl (by decide)
  bl83 := route p.gejAddGe p.feMul gejAddGeRoutesOk 83 18 (by decide) rfl (by decide)
  bl87 := route p.gejAddGe p.feSub gejAddGeRoutesOk 87 19 (by decide) rfl (by decide)
  bl91 := route p.gejAddGe p.feMul gejAddGeRoutesOk 91 20 (by decide) rfl (by decide)
  bl94 := route p.gejAddGe p.gejDouble gejAddGeRoutesOk 94 21 (by decide) rfl (by decide)
  bl101 := route p.gejAddGe p.gejCmov gejAddGeRoutesOk 101 22 (by decide) rfl (by decide)
  bl115 := route p.gejAddGe p.gejCmov gejAddGeRoutesOk 115 23 (by decide) rfl (by decide)
  bl119 := route p.gejAddGe p.gejCmov gejAddGeRoutesOk 119 24 (by decide) rfl (by decide)


end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
