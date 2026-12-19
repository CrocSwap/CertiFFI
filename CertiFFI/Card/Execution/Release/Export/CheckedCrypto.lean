/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.AccessDecode

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Execution.Proof.Faults

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]



theorem CheckedAccess.btiCons [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    (tr : TrapProjection) {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (D : Impl.BtiStep.ExecSpec d.Fields)
    {ks : List Nat} (casesEq : d.cases = Impl.BtiStep.cases D f.seeIndex ks)
    (body : ∀ {W : Footprint} {x : State} a,
      AccessExit W x (D.prog a)) (rest : CheckedAccess fs) : CheckedAccess (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · have can : fullInventory g = some (fullInstance.valid g d eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd
        cases Option.some.inj (hd.symm.trans eq)
        rfl
      · rename_i hd
        rw [eq] at hd
        cases hd
    obtain rfl := Option.some.inj (can.symm.trans hw)
    intro W x hs hd cs hc R _ _ a
    change Case d.Fields at cs
    change cs ∈ d.cases at hc
    rw [casesEq] at hc
    simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact AccessExit.decodePrefix hd hs _ (AccessExit.closed.bumps ks (body a))
    · exact AccessExit.decodePrefix hd hs _
        (AccessExit.closed.bumps ks (AccessExit.eodW tr true (body a)))
  · exact rest _ tail _ hw

theorem AccessExit.cryptoVec {W : Footprint} {x : State} (tr : TrapProjection)
    {n : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs → BitVec n) :
    AccessExit W x (Impl.VectorResult.prog sites dst value) :=
  checkAdvSimd tr (closed.bumps _ (writeV _ _))

open IsaWitness.Forms.Impl.Forms.Crypto

def formsCrypto : List Form :=
  [AESD.form, AESE.form, AESIMC.form, AESMC.form, BCAX.form, EOR3.form, PMULL.form, RAX1.form,
      SHA1C.form, SHA1H.form, SHA1M.form, SHA1P.form, SHA1SU0.form, SHA1SU1.form, SHA256H2.form,
      SHA256H.form, SHA256SU0.form, SHA256SU1.form, SHA512H2.form, SHA512H.form, SHA512SU0.form,
      SHA512SU1.form, SM3PARTW1.form, SM3PARTW2.form, SM3SS1.form, SM3TT1A.form, SM3TT1B.form,
      SM3TT2A.form, SM3TT2B.form, SM4E.form, SM4EKEY.form, XAR.form]

theorem checkedCrypto [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] (tr :
    TrapProjection) : CheckedAccess formsCrypto := by
  refine
    CheckedAccess.btiCons tr AESD.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr AESE.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr AESIMC.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr AESMC.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr BCAX.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr EOR3.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr PMULL.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr RAX1.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA1C.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA1H.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA1M.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA1P.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA1SU0.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA1SU1.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA256H2.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA256H.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA256SU0.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA256SU1.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA512H2.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA512H.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA512SU0.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SHA512SU1.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3PARTW1.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3PARTW2.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3SS1.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3TT1A.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3TT1B.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3TT2A.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM3TT2B.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM4E.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr SM4EKEY.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr XAR.data rfl _ rfl ?_ <|
    CheckedAccess.nil
  all_goals
    intro W x a
    first
    | exact AccessExit.closed.test (AccessExit.cryptoVec tr _ _ _) AccessExit.undefined
    | exact AccessExit.closed.test (AccessExit.checkAdvSimd tr
        (AccessExit.closed.bumps _ (AccessExit.writeV _ _))) AccessExit.undefined
    | unfold PMULL.exec
      simp only
      split
      · apply AccessExit.cryptoVec tr
      · split
        · exact AccessExit.closed.test (AccessExit.cryptoVec tr _ _ _) AccessExit.undefined
        · exact AccessExit.undefined

end CertiFFI.Card.Execution.Release.Export.Access
