/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Readiness

/-! The memory-attribute condition carries over registers that agree on the attribute registers and on
the registers that say whether EL0 runs in the host regime. -/
public section
namespace CertiFFI.Card.Rules.Release.Export.HostRegime
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Leak.WalkRegime IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem host0R_eq {r r' : Regs} (features : r'.FeatureImpl = r.FeatureImpl)
    (scr3 : r'.bank_BitVec_64 .SCR_EL3 = r.bank_BitVec_64 .SCR_EL3)
    (hcr : r'.bank_BitVec_64 .HCR_EL2 = r.bank_BitVec_64 .HCR_EL2)
    (scr : r'.bank_BitVec_32 .SCR = r.bank_BitVec_32 .SCR) : host0R r' = host0R r := by
  have f : featureAt r' = featureAt r := funext fun x => by simp only [featureAt,features]
  have h1 : Register.SCR_EL3.get r' = Register.SCR_EL3.get r := scr3
  have h2 : Register.HCR_EL2.get r' = Register.HCR_EL2.get r := hcr
  have h3 : Register.SCR.get r' = Register.SCR.get r := scr
  have e1 : haveEL r' = haveEL r := by unfold haveEL; rw [f]
  have e2 : haveAArch64 r' = haveAArch64 r := by unfold haveAArch64; rw [f]
  have e3 : haveAArch32EL r' = haveAArch32EL r := by unfold haveAArch32EL; rw [f]
  have e4 : scrGen r' = scrGen r := by unfold scrGen; rw [e2,h1,h3]
  have e5 : secBelowR r' = secBelowR r := by unfold secBelowR; rw [e1,e2,e4,f]
  have e6 (el : BitVec 2) : elUsingR el r' = elUsingR el r := by
    unfold elUsingR; rw [e1,e2,e3,e5,h1,h2,f]
  have e7 : el2EnabledR r' = el2EnabledR r := by unfold el2EnabledR; rw [e1,e4,e6,h1,f]
  unfold host0R
  rw [e6,e7,h2,f]

theorem mair_congr {r r' : Regs} (h : MairEncodingsWellFormed r)
    (features : r'.FeatureImpl = r.FeatureImpl)
    (scr3 : r'.bank_BitVec_64 .SCR_EL3 = r.bank_BitVec_64 .SCR_EL3)
    (hcr : r'.bank_BitVec_64 .HCR_EL2 = r.bank_BitVec_64 .HCR_EL2)
    (scr : r'.bank_BitVec_32 .SCR = r.bank_BitVec_32 .SCR)
    (mair1 : r'.bank_BitVec_64 .MAIR_EL1 = r.bank_BitVec_64 .MAIR_EL1)
    (mair2 : r'.bank_BitVec_64 .MAIR_EL2 = r.bank_BitVec_64 .MAIR_EL2) :
    MairEncodingsWellFormed r' := by
  have f (x : Feature) : featureAt r' x = featureAt r x := by simp only [featureAt,features]
  have h1 : Register.MAIR_EL1.get r' = Register.MAIR_EL1.get r := mair1
  have h2 : Register.MAIR_EL2.get r' = Register.MAIR_EL2.get r := mair2
  have h0 := host0R_eq features scr3 hcr scr
  unfold MairEncodingsWellFormed MairByteOk at h ⊢
  simpa only [f,h0,h1,h2] using h

end CertiFFI.Card.Rules.Release.Export.HostRegime
end
