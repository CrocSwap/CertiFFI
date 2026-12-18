# D2475 evidence: TBI tag-closure, IRQ-window positive test + old-footprint negative control

Scratch evidence (not in the default build), for Doug's D2474/D2475 batch.

## Pinned build
- IsaWitness: release v0.1, 2ac48d6263827006272c1ddb5cad7a170600421e (phasec's pin).
- OSWitness: branch `irqw/tagclose` 6b3a0b7 (D2475 draft, reviewer-2 ACCEPTED), on ce9a23d.
- phasec: this branch `irqw/d2475-phasec`, on `splice/d2474` e37d1c70 (tag-interior
  `SignerFootprint`, `CardClosedDefs.lean`), plus the `RseqCsIsolated` change in
  `CertiFFI/Generic/Card/LessThanBit/EnvQuiet.lean` (needed by the OSW patch).

## Trust accounting (reviewer-2 MED-1)
`RseqCsIsolated` is a premise on the deployment's kernel state, and it is STRENGTHENED: from "no
rseq_cs byte is a vvar byte" to "no rseq_cs byte is a top-byte alias of any vvar byte". It
compensates for the widened env allowance (tag-closed `VvarUpdate`). The old premise and the old
raw allowance were jointly vacuous under TBI0 = 1 (D2474 `vvarWordStep_frozen`): every vvar update
was a no-op. Net effect: we stop assuming Linux leaves vvar aliases untouched, and assume a layout
fact instead. That fact must be DISCHARGED where cited. It holds on the deployment when vvar and
rseq_cs differ below bit 56 (user vvar near 0xfffff7ffa000, rseq_cs in the signer data near
0xaaaa...); cite the LaunchCfgK / D-LINUXMAP row bounding the two VAs. Witness discharges:
`rseqIso_kW` (IsCanonical / LessThanBit witnesses), `CardClosedWitness.rseqIso_kR` (splice).

## Land condition
A full phasec build on the batch tip against OSW `irqw/tagclose` is REQUIRED before landing (sve-v
pland or a boss-budgeted run): raw consumers of `MemConfinedRes`, `CallOutcome`,
`framed_keeps_perms` may break. Only `EnvQuiet`/`TrustV`/`Generic` and their deps were rebuilt here.
- `Old.lean`: the pre-fix `CardClosedDefs.lean` at f70a5619 with `SignerFootprint` renamed
  `OldFootprint` (the negative control's named old definition). `Fixed.lean`: byte copy of
  e37d1c70 `CardClosedDefs.lean` (linecert-fam).

## Files
- linecert-fam: `Bridge` (from irqwitness D2474-tbiBridge), `QPre` (stQ with the vvar seq word
  0xffffffff at PA 0x20160..3), `QWalk`, `QOffset`, `QFrame`, `TagDefs` (recQ, baseVA = 0x160),
  `TagTest` (frame, confined, seqInc, fixedKept, oldFails), `TagMap` (mapEq), `TagCoverage`
  (protectedPrefix), `TagPatch` (`tested`: vvarWordStep under the TagAlias clause), `Probe`.
- irqwitness: `CardQ` (`CardEntryS`/`ResidentX` at stQ), `IrqWindow` (`TagTest.irqWindow`),
  `ProbeW` (axioms).

## Result
`TagTest.irqWindow`: in one window at `stQ` (card word 0, CNTV IRQ pending): a named env step (a
tag-closed vvar time update, seq 0xffffffff → 0, changing the alias 0x0100000000000160 too), the
view kept on the tag-interior `SignerFootprint` and NOT on `OldFootprint`, `CardEntryS`/`ResidentX`
at stQ, the IRQ entry (`irqCycle`) and its Linux event (async, silent, `.block`): `OwnStepW`'s third
arm. Axioms: propext, Classical.choice, Quot.sound. Unprovable on unpatched OSW
(D2474 `vvarWordStep_frozen`). Synthetic vvar (0x160 in stQ's zero page): no Linux launch claim.

## Rebuild
See `build.sh` (needs the OSW overlay of `irqw/tagclose` and the 22 CertiFFI deps + the card
modules `Generic`/`TrustV` built against it).
