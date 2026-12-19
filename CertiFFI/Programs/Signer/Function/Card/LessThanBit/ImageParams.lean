/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsConf
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsRest
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsImage
public import CertiFFI.Card.Execution.Assumptions.Premises

public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParams

D2311 phase 1, interfaces (Doug D2334; design note D2311 v5.8-FINAL §3). Definitions only, plus the
exact-split lemma for `CardEntryS`. No new premise, no axiom.

* `ChipConfAt s` (piece C1, (b) only): the chip-conformance fields of `CardEntryS` at a view state:
  `ChipPremises` at `seeReset s`, FEAT_DIT/FEAT_SSBS, and (Doug D2404 (a)) FEAT_NV2/FEAT_GCS/
  FEAT_PMUv3_ICNTR off. Per l6-contract's clause map (note §2.1),
  these are the pure-(b) fields. The mixed fields stay in `CardEntrySRest` until their per-field
  split: `host` (D-VHE (a) + SCR_EL3.IRQ (b)), `os` (kernel-maintained (a) + Debug.Off reset
  values (b) + MemPremises model), `run` ((b)+(a)) and `cfg0` ((a) + PARange (b)).
* `CardEntrySRest`: every other field of `CardEntryS`, i.e. the (a)/(c)/model fields and the mixed
  fields named above.
* `cardEntryS_iff`: `CardEntryS = ChipConfAt ∧ CardEntrySRest`, exactly. The split loses no field
  and adds none.
* `CardImage` (note §3, the program interface (c)): the image and the card's offsets. The seal
  position marker `sealRetOff` is the v1_seal RETURN offset, after seccomp and before the marker-
  writing `bl`. It is NOT `sealOff`: the marker PC `lb + sealOff` is reached only when `sign`
  returns (irqwitness MED-E). The (c) facts over the image (L4 `NoVdsoAfterSeal`, L7
  `SealRetBeforeMarker`) are stated in phase 2, so phase 1 keeps the data only.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

/-- The split is exact: `CardEntryS` is `ChipConfAt` plus `CardEntrySRest`, with no field lost or
added. -/
theorem cardEntryS_iff (base pa pb : BitVec 64) (s : State) :
    CardEntryS base pa pb s ↔ ChipConfAt s ∧ CardEntrySRest base pa pb s :=
  ⟨fun h => ⟨⟨h.chip, h.feat, h.featOff⟩, ⟨h.rdd, h.leafA, h.leafB, h.walks, h.host, h.os, h.run,
      h.cfgScope, h.emu, h.user, h.cfg0, h.btypeNext, h.tlb, h.a64⟩⟩,
   fun ⟨c, r⟩ => ⟨r.rdd, r.leafA, r.leafB, r.walks, r.host, c.chip, r.os, r.run, r.cfgScope, r.emu,
      r.user, r.cfg0, r.btypeNext, c.feat, c.featOff, r.tlb, r.a64⟩⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
