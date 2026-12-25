/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
/-!
# `Release.Export.ObsKeepFacts`: configuration facts across `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep`, and `PSTATE` agreement

For the CT0 card's frames (`Export.CT0T6`'s `hfrR`/`hfrF`), which carry `ObsKeep`:
* `implParams_of_obsKeep`: `ImplementationParametersWellFormed` is kept (its reads, `implLocs`, are
  all `BookFree`);
* `census_of_obsKeep`: `CensusReady` is kept (its reads, `keepLocs`, are all `BookFree`);
* `featureAt_of_obsKeep`: every feature lookup is kept (`ObsKeep.feat`);
* `agree_pstate`: register agreement on a `PSTATE` field gives that field's equality (the
  `PSTATE` case of `TwoRunRegAgree`'s bank lemmas);
* `featureAt_congr`: equal `FeatureImpl` gives equal feature lookups.
-/

@[expose] public section
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFacts
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

/-- `ImplementationParametersWellFormed`'s reads are `BookFree`. -/
private theorem implLocs_bookFree : ∀ l ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame.implLocs, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.BookFree l = true := by
  decide +kernel

/-- `CensusReady`'s reads are `BookFree`. -/
private theorem keepLocs_bookFree :
    ∀ l ∈ CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.keepLocs, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.BookFree l = true := by
  decide +kernel

/-- Equal `FeatureImpl` gives equal feature lookups. -/
theorem featureAt_congr {r r' : Regs} (h : r.FeatureImpl = r'.FeatureImpl) (f : Feature) :
    featureAt r f = featureAt r' f :=
  IsaWitness.Std.featureAt_congr h f

/-- `ObsKeep` keeps every feature lookup. -/
theorem featureAt_of_obsKeep {s t : State} (hk : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f :=
  IsaWitness.Std.featureAt_congr hk.feat f

/-- Agreement on a `PSTATE` field gives that field's equality. -/
theorem agree_pstate {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {f : PField}
    (hf : Loc.pstate f ∈ ls) : PField.get f r.PSTATE = PField.get f r'.PSTATE := by
  have e := congrArg (fun q : Regs => PField.get f q.PSTATE) (h _ hf)
  cases f <;> simpa [Loc.copy, PField.get, PField.set] using e

/-- `ObsKeep` keeps `ImplementationParametersWellFormed`. -/
theorem implParams_of_obsKeep {s t : State} (hk : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t)
    (h : ImplementationParametersWellFormed s.regs) :
    ImplementationParametersWellFormed t.regs := by
  have hb : ∀ reg : Bank_Int, Loc.bInt reg ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame.implLocs →
      t.regs.bank_Int reg = s.regs.bank_Int reg := fun reg hr => by
    have e := congrArg (fun q : Regs => q.bank_Int reg) (hk.out _ (implLocs_bookFree _ hr))
    simpa [Loc.copy] using e.symm
  have h1 : Register.__max_implemented_sveveclen.get t.regs =
      Register.__max_implemented_sveveclen.get s.regs := hb _ (by simp [CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame.implLocs])
  have h2 : Register.__max_implemented_smeveclen.get t.regs =
      Register.__max_implemented_smeveclen.get s.regs := hb _ (by simp [CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame.implLocs])
  simpa only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, h1, h2,
    featureAt_of_obsKeep hk] using h

/-- `ObsKeep` keeps `CensusReady`. -/
theorem census_of_obsKeep {s t : State} (hk : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t) (h : CensusReady s.regs) :
    CensusReady t.regs :=
  CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.census_of_agree
    (fun l hl => hk.out l (keepLocs_bookFree l hl)) h

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFacts
