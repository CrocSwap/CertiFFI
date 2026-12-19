/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2gKitDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpRes
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Sys
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3Undef
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserEntryFlags
@[expose] public noncomputable section
set_option autoImplicit false
/-!
# `Release.Export.D2049.IrqwV2gKit`: D2049 witnesses for D2376 V2g's shared helpers

* `CardFetchAbortExit.receiptBits0`: the entry receipt of an actual data abort, at
  `IscSealWitness.stS`'s execute state (S3 start bundle reach, SEE-set, `SvebM1b.site_mem`'s
  `ExecW`): a stage-1 level-3 translation fault of a GPR load, taken by
  `S3DataAbort.dataAbort_take`.
* `CardFetchAbortExit.hcr_of_restore`: the empty footprint (its restore is the identity).
* `CardFetchAbortExit.el2En_congr`: `IscSealWitness.stS` against itself.
* `UserFetchFaultAt.reach_fetch_scope`: V2f's fetch-fault bundle (`IrqwV2fKit.w_fetchFault_at`:
  `LtbFaultWitness.stF`, its S3 bundle, reach and aligned PC).
-/
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2gKit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness IsaWitness.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles Sail ArmFull
open CertiFFI.Card.Rules.Release.Export.SveV1Closed

attribute [local instance] modelFacts_ForArch modelFacts_Add_PairReads step_S3Undef step_StepFacts

theorem shape0 : IsaWitness.Std.Exception.TranslationFaultShape fault0 :=
  ⟨Or.inl rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- D2049 joint witness of: CardFetchAbortExit.receiptBits0. -/
theorem w_receiptBits0 :
    Exists fun {s} =>
      Exists fun {t} =>
        Exists fun {el} =>
          Exists fun {rec} =>
            Exists fun {ret} => Exists fun {sub} =>
              IsaWitness.Std.Exception.Iesb.Receipt sub el rec ret 0 s t := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  obtain ⟨-, -, eS, -, -⟩ := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_mem 0 H r
  have hEW := eS.1.1
  have frame := hEW.2.1
  have not16 : (Register.SEE.set 0 sX.regs).«__ThisInstrEnc» ≠ .__T16 := by
    rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, tE, -, -, -, -, -, -, -, -, -, -, receipt, -⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.Facts.dataAbort_take
      { sX with regs := Register.SEE.set 0 sX.regs } { sX with regs := Register.SEE.set 0 sX.regs }
      0#64 fault0 hEW.1 frame.1.1 frame.1.2.1 frame.1.2.2 not16 rfl shape0 rfl
  exact ⟨_, _, _, _, _, _, receipt⟩

/-- D2049 joint witness of: CardFetchAbortExit.hcr_of_restore. -/
theorem w_hcr_of_restore :
    Exists fun {fp : IsaWitness.Std.Footprint} =>
    Exists fun {a : ArmFull.Regs} =>
      Exists fun {b : ArmFull.Regs} =>
        And (Eq (fp.restore a b) a)
          (∀ (w : IsaWitness.Std.Loc),
            List.instMembership.mem fp w →
              Eq (w.overlaps (IsaWitness.Std.Loc.bBitVec_64 ArmFull.Bank_BitVec_64.HCR_EL2))
                Bool.false) :=
  ⟨[], stS.regs, stS.regs, rfl, fun _ h => nomatch h⟩

/-- D2049 joint witness of: UserFetchFaultAt.reach_fetch_scope. -/
theorem w_reach_fetch_scope :
    And IsaWitness.ModelIface.Arch.S3Fetch.Facts
      (And IsaWitness.ModelIface.Arch.S3Interrupt.Facts
        (And IsaWitness.ModelIface.Step.S3SyncEnd.Facts
          (Exists fun {canon} =>
            Exists fun {inv} =>
              Exists fun {s} =>
                Exists fun {s4} =>
                  Exists fun {c} =>
                    Exists fun {acc} =>
                      Exists fun {drawn} =>
                        And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc)
                          (And (IsaWitness.Std.Cycle.ReachFetch s s4 drawn)
                            (Eq (instHMod.hMod s.regs._PC.toNat 4) 0))))) := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hF, hI, hS,
    _, _, _, _, _, _, _, H, hr, hal, -⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2fKit.w_fetchFault_at
  exact ⟨hF, hI, hS, _, _, _, _, _, _, _, H, hr, hal⟩

/-- D2049 joint witness of: CardFetchAbortExit.el2En_congr (`IscSealWitness.stS` against itself). -/
theorem w_el2En_congr :
    And IsaWitness.ModelIface.ModelFacts.ForArch
    (Exists fun {a : IsaWitness.Std.State} => Exists fun {b : IsaWitness.Std.State} =>
      And (IsaWitness.Std.Regime.noAArch32Above b.regs)
        (And (Eq (IsaWitness.Std.featureAt b.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true)
          (And (Eq a.regs.FeatureImpl b.regs.FeatureImpl)
            (Eq (ArmFull.Register.SCR_EL3.get a.regs)
              (ArmFull.Register.SCR_EL3.get b.regs))))) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H
  exact ⟨modelFacts_ForArch, stS, stS, H.ready.noAArch32Above, H.ready.aa64el0, rfl, rfl⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.IrqwV2gKit
