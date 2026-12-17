/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Generic.Card.LessThanBit.TrustV

/-!
# CertiFFI.Generic.Card.LessThanBit.Generic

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

namespace CertiFFI.Generic.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

/-- C1: the pure chip-conformance (b) fields of `CardEntryS` at view state `s`. -/
structure ChipConfAt (s : State) : Prop where
  chip : IsaWitness.Std.Release.ChipPremises (seeReset s)
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  /-- FEAT_NV2, FEAT_GCS, FEAT_PMUv3_ICNTR not implemented (Doug D2404 (a)). -/
  featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false

/-- The fields of `CardEntryS` other than `ChipConfAt`: the deployment (a), program (c) and model
fields, and the mixed fields whose (b) part is split out later (module doc). -/
structure CardEntrySRest (base pa pb : BitVec 64) (s : State) : Prop where
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  leafA : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  leafB : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)
  walks : FetchBacked base (seeReset s)
  host : HostCfg (seeReset s)
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  /-- Model constant (Doug D2404 (a)). -/
  tlb : Register.__tlb_enabled.get s.regs = false
  /-- A64 at the cycle start (Doug D2404 (a)). -/
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

/-- The split is exact: `CardEntryS` is `ChipConfAt` plus `CardEntrySRest`, with no field lost or
added. -/
theorem cardEntryS_iff (base pa pb : BitVec 64) (s : State) :
    CardEntryS base pa pb s ↔ ChipConfAt s ∧ CardEntrySRest base pa pb s :=
  ⟨fun h => ⟨⟨h.chip, h.feat, h.featOff⟩, ⟨h.rdd, h.leafA, h.leafB, h.walks, h.host, h.os, h.run,
      h.cfgScope, h.emu, h.user, h.cfg0, h.btypeNext, h.tlb, h.a64⟩⟩,
   fun ⟨c, r⟩ => ⟨r.rdd, r.leafA, r.leafB, r.walks, r.host, c.chip, r.os, r.run, r.cfgScope, r.emu,
      r.user, r.cfg0, r.btypeNext, c.feat, c.featOff, r.tlb, r.a64⟩⟩

/-- The program interface (c) of the generic card (note §3): the image and the card's offsets,
relative to the image's load base `lb`. Data only in phase 1. -/
structure CardImage where
  img : Image
  /-- The card's entry offset (`base = lb + cardOff`). -/
  cardOff : Nat
  /-- The `Sealed` marker offset (the return address of the post-seal `sign` call). -/
  sealOff : Nat
  /-- The v1_seal RETURN offset: the seal position marker (`sealRet = lb + sealRetOff`). -/
  sealRetOff : Nat
  /-- The card footprint, as a function of the load base. -/
  F : BitVec 64 → OSWitness.Machine.VA → Prop

namespace CardImage
/-- The card's entry address at load base `lb`. -/
def base (I : CardImage) (lb : BitVec 64) : BitVec 64 := lb + BitVec.ofNat 64 I.cardOff
/-- The seal position marker PC at load base `lb`. -/
def sealRet (I : CardImage) (lb : BitVec 64) : OSWitness.Machine.VA := lb + BitVec.ofNat 64 I.sealRetOff
end CardImage

end CertiFFI.Generic.Card.LessThanBit
