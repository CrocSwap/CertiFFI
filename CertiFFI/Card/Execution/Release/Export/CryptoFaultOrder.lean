/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
open IsaWitness.Release.Export.Faults.FaultOrder (adv closed fail writeV)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

namespace FaultOrder

theorem featureWrap {F : Type} (f : Feature) (E : Impl.BtiStep.ExecSpec F)
    (h : ∀ a, FaultOrder (E.prog
    a)) (a : F) :
    FaultOrder ((FeatureProgram.wrap f E).prog a) :=
  closed.test (h a) fail

theorem aes (op : Forms.Crypto.AesOperation) (d n : Fin 32) : FaultOrder (Forms.Crypto.aesProgram
    op d n) :=
  adv (closed.bumps _ (writeV _ _))

end FaultOrder

def formsCryptoFaults : List Form :=
  [Crypto.AESD.form, Crypto.AESE.form, Crypto.AESIMC.form, Crypto.AESMC.form, Crypto.BCAX.form,
      Crypto.EOR3.form, Crypto.PMULL.form, Crypto.RAX1.form, Crypto.SHA1C.form, Crypto.SHA1H.form,
      Crypto.SHA1M.form, Crypto.SHA1P.form, Crypto.SHA1SU0.form, Crypto.SHA1SU1.form,
      Crypto.SHA256H2.form, Crypto.SHA256H.form, Crypto.SHA256SU0.form, Crypto.SHA256SU1.form,
      Crypto.SHA512H2.form, Crypto.SHA512H.form, Crypto.SHA512SU0.form, Crypto.SHA512SU1.form,
      Crypto.SM3PARTW1.form, Crypto.SM3PARTW2.form, Crypto.SM3SS1.form, Crypto.SM3TT1A.form,
      Crypto.SM3TT1B.form, Crypto.SM3TT2A.form, Crypto.SM3TT2B.form, Crypto.SM4E.form,
      Crypto.SM4EKEY.form, Crypto.XAR.form]

theorem checkedCryptoFaults : CheckedFaults formsCryptoFaults := by
  refine
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.AESD.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.AESE.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.AESIMC.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.AESMC.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.BCAX.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.EOR3.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.PMULL.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.RAX1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA1C.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA1H.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA1M.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA1P.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA1SU0.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA1SU1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA256H2.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA256H.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA256SU0.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA256SU1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA512H2.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA512H.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA512SU0.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SHA512SU1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3PARTW1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3PARTW2.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3SS1.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3TT1A.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3TT1B.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3TT2A.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM3TT2B.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM4E.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.SM4EKEY.data rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Crypto.XAR.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, IsaWitness.Release.Export.Faults.FaultOrder.cases _ _ _ (fun a => ?_)⟩
    first
     | exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.featureWrap _ _ (fun _ => IsaWitness.Release.Export.Faults.FaultOrder.vector _ _ _) a
     | exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.featureWrap _ _ (fun _ => CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.aes _ _ _) a
     | exact CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded (IsaWitness.Release.Export.Faults.FaultOrder.vector _ _ _)
         (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.guarded (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.featureWrap _ _ (fun _ => IsaWitness.Release.Export.Faults.FaultOrder.vector _ _ _) a)
             IsaWitness.Release.Export.Faults.FaultOrder.fail)

end CertiFFI.Card.Execution.Release.Export.Faults
