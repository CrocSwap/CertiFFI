/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3N
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosedWitness

/-!
# Launched card evidence under D2487 (iii)

The three-cycle execution omits the seal. The statement exercise uses
separate runs for launch and sealed entry and exercises the window at
entry only. Its A2 entry has a wrapped base and aliased operands. The
four per-step exemptions on the launched claim still apply (D2488).
Neither conjunct supplies a launched execution reaching the card.

The third item is external. C-fidelity checks the launched claim's T0
stamp and audit in tools/ladder.tsv. This theorem covers the Lean items.
-/
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Generic.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Release.Export.T3NLaunch
open CertiFFI.Generic.Card.T3N
open CertiFFI.Generic.Card.WitnessType

set_option maxHeartbeats 4000000 in
theorem launched_exercises :
    (∃ (a : Setup) (n : Never), n.OK a ∧ C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
      (∀ c ∈ n.obs, c.trace.singleThreaded ∧
        ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
          (.AK_ifetch ()) false ∈ c.trace.log) ∧ n.launch = launch ∧
      n.obs.length = 3 ∧
      sealPos (n.proj a) (a.image.sealRet a.r.base) (n.run a) = none ∧
      ∀ i < 4, ∃ p, prevState (n.run a) a.r.main ((n.run a).states a.r.main) i = some p ∧
        ¬ Sealed a.r.base Facts.sealOff (userSide p)) ∧
    (phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed
      ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
        "concl→∃k0∃ys∃ks.2.2→→.2"]
      ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
        "concl→∃k0∃ys∃ks.2.2→→.2"]) :=
  ⟨never_witness, A2W.card_v1C_launched_closed_witness⟩

end CertiFFI.Programs.Signer.Runtime.T3
