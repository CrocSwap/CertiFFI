/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockBarWitness
open IsaWitness.Std.MemModel.Bridge (RunTrace)
@[expose] public section
/-!
# D2049 joint witnesses for Lane CO memmodel exports, batch 2 (boss 084521)

The main `MemModelConcurrency` claims, witnessed at the concrete runs of the Lane CO witness
modules (docs/memmodel/D2049-WITNESS-STATUS.md), in the D2049 gate's joint-type form:
* `drf_sc_run`, `local_drf_run`, `runMT_multiPE`: the 2-thread message-passing run
  (`MemModelMPWitness`), every hypothesis at variant `{}`; `local_drf_run`'s `P` is `True`.
* `crossAgentForward_of_atomic_drf`: the SWPA run with an OS step (`MemModelConcurrencyWitness`).
* `lxsx_run_atomic`, `runMTX_multiPE`: the LDXR/STXR run (`MemModelLLSCWitness`), pair `e3`-`e4`.
* `MemModelSeqlockRun.conformsRunMTA_of_bar`: the seqlock run's `Bar.conformsBar`, at the
  default (EL0, all features off) admissible configuration; a hand-built run family, so the Sail
  C2 premise remains W1/W3/W4.
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
open CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
open CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
open CertiFFI.Card.Rules.Release.Export.MemModelRunB
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness.Bar
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelD2049W2
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread

theorem mp_drf_sc :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex ∧ Cat.Consistent v ex ∧
        DRFSC.DataRaceFree v ex :=
  ⟨_, _, {}, _, MemModelMPWitness.realizes {}, MemModelMPWitness.consistent {},
    MemModelMPWitness.drf {}⟩

theorem mp_local_drf :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex ∧ Cat.Consistent v ex ∧
        ∃ P, DRFSC.DataRaceFreeAt v ex P :=
  ⟨_, _, {}, _, MemModelMPWitness.realizes {}, MemModelMPWitness.consistent {}, _,
    MemModelMPWitness.drf {}⟩

theorem mp_runMT :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex :=
  ⟨_, _, {}, _, MemModelMPWitness.realizes {}⟩

theorem conc_atomic_drf :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toIface thr ex ∧ Cat.Consistent v ex ∧
        IsaWitness.Std.MemModel.Conformance.BlocksAtAtomicMT v R.toIface ex ∧
        DRFSC.DataRaceFreeAt v ex IsaWitness.Std.MemModel.Conformance.RunEv.IsUser ∧
        IsaWitness.Std.MemModel.Conformance.StepForward R.toIface (DRFSC.hb ex) :=
  ⟨_, _, {}, _, MemModelConcurrencyWitness.witness {}⟩

theorem llsc_lxsx :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMTX v R.toIface thr ex ∧ Cat.Consistent v ex ∧
        ∃ r w, IsaWitness.Std.MemModel.Conformance.runLxsxMT R.toIface thr r w ∧
          IsaWitness.Std.MemModel.Conformance.NoPoInterveningWrite v ex r w ∧
          ∃ w0, ex.rf w0 r :=
  ⟨_, _, {}, _, MemModelLLSCWitness.realizesX {}, MemModelLLSCWitness.consistent {}, _, _,
    MemModelLLSCWitness.pair, MemModelLLSCWitness.hnone {}, _, MemModelLLSCWitness.rf13⟩

theorem llsc_runMTX :
    ∃ (R : RunTrace) (thr : Nat → Nat) (v : Variant)
      (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface)),
      IsaWitness.Std.MemModel.Conformance.RealizesRunMTX v R.toIface thr ex :=
  ⟨_, _, {}, _, MemModelLLSCWitness.realizesX {}⟩

/-- The premise shape of `conformsRunMTA_of_bar` is satisfiable: `ExecutesRun` is `Bar.Exec`, the
singleton `{runB, thr}` (inhabited: `Bar.exec_runB`). `runB` is HAND-BUILT (the bridge run lifted
with `s0 = default` and hardware memory `∅`), not a Sail execution, so per D2049 this does NOT
discharge the Sail C2 premise, which remains W1/W3/W4 (burn-5 N1). -/
theorem seq_conformsBar :
    ∃ (C : ChipMemConfig) (ExecutesRun : IsaWitness.Release.Export.MemModelRunB.SailRunB → (Nat → Nat) → Prop),
      MemModelSeqlockRun.ConformsRunMTBarSail C ExecutesRun :=
  ⟨⟨{}, nofun, nofun, nofun, rfl, rfl⟩, _, MemModelSeqlockRunWitness.Bar.conformsBar _⟩

end CertiFFI.Card.Rules.Release.Export.MemModelD2049W2
