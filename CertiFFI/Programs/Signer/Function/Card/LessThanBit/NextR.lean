/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewR
public import CertiFFI.Card.Rules.Release.Export.SvebNextR
public import CertiFFI.Card.Rules.Release.Export.S3RebuildR

/-!
# The next word's residency-free facts (D2376 V3a-3c-3)

`S3RebuildR.s3RebuildR` rebuilds the S3 start at the next cycle from `NextWordFactsR`, which
does not ask the next word's code bytes to be resident. This file derives `NextWordFactsR` at
a line word from the card's residency-free views:

* `fetchWord_eq_of_codeR`: under `CodeR` and the PC tie `PC = base + 4k`, any word the EL0
  fetch returns at the PC is the line's word `k` (isaw `SvebNextR.fetchWord_eq_of_reads`);
* the fetch walk's facts from `CodeLeafOK` (isaw `SvebNextR.hcfgR_of_codeLeaf`);
* `nextWordFactsR_of_views`: the bundle, given the configuration facts (as `hcfg_next` gives
  them), the alignment and the static word facts of line word `k`.
-/

open IsaWitness.Release.Export.S3RebuildR (NextWordFactsR)
@[expose] public section

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.S3RebuildR
open CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3Rebuild

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- **Any word the EL0 fetch returns at the PC is the line's word** (`NextWordFactsR.hword`). -/
theorem fetchWord_eq_of_codeR {base : BitVec 64} {u : State} {k : Nat} (hR : CodeR base u)
    (hk : k < 35) (hp : u.regs._PC = base + BitVec.ofNat 64 (4 * k)) :
    ∀ x, fetchWord? u u.regs._PC = some x → x = codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3) := by
  rw [hp]
  have r : ∀ i, i < 4 →
      (el0FetchPA? u (base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 i)).isSome →
      el0ReadByte? u (base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 i) = some (cb k i) :=
    fun i hi => hR k hk i hi
  have r0 := r 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at r0
  exact IsaWitness.Release.Export.SvebNextR.fetchWord_eq_of_reads r0 (r 1 (by decide))
    (r 2 (by decide)) (r 3 (by decide))

/-- **D2376 3c-3: the next word's residency-free facts** at line word `k` from the card views:
`CodeR` (content where fetchable) and `CodeLeafOK` (the fetch walk), with the PC tie, the
configuration facts (as `SvebM1b.hcfg_next` gives them), the alignment and the static facts of
the word. No code byte is asked to be resident. -/
theorem nextWordFactsR_of_views {inv : InventoryWitnesses} {base : BitVec 64} {u : State}
    {k : Nat} (hR : CodeR base u) (hL : CodeLeafOK base u) (hk : k < 35)
    (hp : u.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hcfg : ∃ (c : Cfg) (acc : AccessDescriptor), ifetchAcc u = some acc ∧
      InScope u u.regs._PC acc c ∧ c.oaBits < 56)
    (hal : u.regs._PC.toNat % 4 = 0)
    (hcls : ∃ f, classifyForm (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f ∧
      (inv f).isSome)
    (hldxp : LdxpOverlap128Word (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false)
    (himp : ImpDefSysWord (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false)
    (hesb : EsbWord (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false)
    (h357 : WordOK357S (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)))
    (hretry : ∀ f0 f, classifyForm (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f0 →
      classifyFormAbove f0.seeIndex (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f →
        (inv f).isSome) :
    NextWordFactsR inv u (cb k 0) (cb k 1) (cb k 2) (cb k 3) := by
  obtain ⟨c, acc, ha, hIn, hoa⟩ := hcfg
  obtain ⟨r, b⟩ := CertiFFI.Card.Rules.Release.Export.SvebNextR.hcfgR_of_codeLeaf hL hk hp hIn.cfg
  exact ⟨⟨c, acc, ha, hIn, hoa, r, b⟩, hal, fetchWord_eq_of_codeR hR hk hp, hcls, hldxp, himp,
    hesb, h357, hretry⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit

end
