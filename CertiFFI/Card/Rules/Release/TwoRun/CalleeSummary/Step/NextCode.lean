/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
/-!
# `Release.TwoRun.CalleeSummary.Step.NextCode`: `nextWordFacts_at`'s code premises (D2309)

From the code image at the next cycle start `seeReset t` and the configuration carried by the
cycle (`cycle_hops`): `hcode` (`CodeAtPC` at the next PC) and `hdesc` (the fetch walk of the next
PC, under the current PC's configuration, reads backed RAM) of `LineCert.nextWordFacts_at`.
-/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

/-- **The next word's code premises.** `u` is the current cycle start, `v` the next; the code
image holds at `v`; the next PC is `base + k` in the image (4 bytes), in the current PC's VA
range; the configuration is kept from `u` to `v`. -/
theorem next_code {u v : State} {base : BitVec 64} {len : Nat} {img : Nat → BitVec 8}
    (hci : CodeImg v base len img) (hcfg : ∀ x, cfgAt v x = cfgAt u x)
    {k : Nat} (hk : k + 3 < len) (hpc : v.regs._PC = base + BitVec.ofNat 64 k)
    (hrange : v.regs._PC.getLsbD 55 = u.regs._PC.getLsbD 55) :
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC v v.regs._PC (img k) (img (k + 1)) (img (k + 2)) (img (k + 3)) ∧
      ∀ c, cfgAt u u.regs._PC = some c →
        ∀ a ∈ (translate c (memOf v) IsaWitness.Std.UserView.fetchAccess v.regs._PC).reads,
          ∀ i < 8, (v.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  refine ⟨hpc ▸ hci.codeAt hk, fun c hc => ?_⟩
  have hv : cfgAt v v.regs._PC = some c := by
    rw [hcfg, UserView.cfgAt_sameVARange u v.regs._PC u.regs._PC hrange]
    exact hc
  have hb := hci.backed (k := k) (by omega)
  rw [← hpc] at hb
  exact hb c hv

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
