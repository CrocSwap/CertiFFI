/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.WitnessType
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed
/-!
# CertiFFI.Programs.Signer.Runtime.WitnessTypeCheck

`phasec_witness_type%` at the two concrete claims, with their tools/claims.tsv unexercised ids and
Doug D2106's by-id ids (launched ids after the D2118 un-nest; review-ct 02:47Z: one checked use per real claim). If a claim statement
changes so an id goes stale or repeats, this module fails to build. No declarations.
-/

set_option autoImplicit false

example : Prop := phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C'_signer
  ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
   "concl→∃k0∃ys∃ks.2→→.2"]
  ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
   "concl→∃k0∃ys∃ks.2→→.2"]

example : Prop := phasec_witness_type% CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed
  ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
   "concl→∃k0∃ys∃ks.2.2→→.2"]
  ["hTV→∃k0∃ys∃ks.1.2.2.2.2.1", "hTV→∃k0∃ys∃ks.2.2→.2.2", "concl→∃k0∃ys∃ks.1.2.2.2.2.1",
   "concl→∃k0∃ys∃ks.2.2→→.2"]
