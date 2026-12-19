/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpClose
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0O3CO13b
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCardWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts

/-! # `LessThanBit.CT0WLdpWitness`: the `LDP` start label on a related entry pair (D2049)

`ltbSL_of_entry`: if two card states are related at the entry label `ltbM 0` (the entry scope
and `CardEntryC` on both), then after the SEE reset (`o3c`) they are related at word 0's `LDP`
start label `ltbSL 0 x0w`, given `ReadyCfg` and `LdpReadFacts` at both reset states. Assembly
only: `o3c`, then the two extra conjuncts.

D2049 (reviewer-2, 06:23Z): `O9bWordL 0 x0w` (`CT0WLdpClose.o9bL_0c`) is non-vacuous when its
start label holds on a real pair. At CT0's witness pair (`stK true`, `stK false`, related by
`ltbM 0` per `CT0Run.ct0C_nonvacuous`), `seeReset (stK k) = stK k`, `ReadyCfg` is
`CT0LdpCard.readyCfg_stK`'s and `LdpReadFacts` is `CT0LdpCard.ldpReadFacts_stK`'s, so this
lemma gives
`SLow (ltbSL 0 x0w) (stK true) (stK false)`. Word 0 only: the start labels of words 1, 12 and 15
are reached through the CT0 chain, covered by the chain's own witness; no per-word witness is
claimed for them.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpWitness
set_option autoImplicit false

/-- The two extra conjuncts at CT0's witness states. -/
theorem ldp_rows_stK (k : Bool) :
    ReadyCfg (seeReset (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK k)) ∧
    LdpX CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK x0w
      (seeReset (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK k)) := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts.ct0_witness_facts.2.1 k]
  exact ⟨⟨(CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.readyCfg_stK k).1,
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.readyCfg_stK k).2,
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.chip k).nonSecure⟩,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.ldpReadFacts_stK k⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real]

/-- Word 0's `LDP` start label on the SEE reset of an entry-related pair. -/
theorem ltbSL_of_entry (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) {s s' : State}
    (hs : SLow (ltbM I hI (real := real) base pa pb sec r0 0) s s')
    (hR : ReadyCfg (seeReset s)) (hR' : ReadyCfg (seeReset s'))
    (hL : LdpX sec x0w (seeReset s)) (hL' : LdpX sec x0w (seeReset s')) :
    SLow (ltbSL base pa pb sec r0 0 x0w) (seeReset s) (seeReset s') := by
  have h := o3c I hI (real := real) base pa pb sec r0 0 (by decide) s s' hs
  exact ⟨h.1, ⟨⟨⟨h.2.1.1.1, hR⟩, hL⟩, h.2.1.1.2⟩, ⟨⟨⟨h.2.2.1.1, hR'⟩, hL'⟩, h.2.2.1.2⟩⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpWitness
