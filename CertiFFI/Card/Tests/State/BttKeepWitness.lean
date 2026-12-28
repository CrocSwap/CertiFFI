/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.BttKeep
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness

/-!
# Non-vacuity of `BttKeep`'s bundle (Doug D2049 item 3)

`bttBundle_witness`: the S3 bundle `BttKeep.BttBundle` (the hypotheses of `userCycle_bttKeep`,
`instrCycle_bttKeep` and, per state, `userCycle_bttKeep_seq`) holds at the concrete readable User
start `W11.st` (`seeReset st = st`), at the card's `fullInventory`. Built as
`CycleKeepsUserSplitPLWitness.witness` builds its bundle: `readable_start_sat`'s
`L1CycleStartPremises357S`, `CfgScope`, the W11 word's `WitnessedRetry`, `runScope_of_word357S`.
-/

open IsaWitness.Release.Export.BttKeep (BttBundle)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
namespace CertiFFI.Card.Rules.Release.Export.BttKeep
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- **Non-vacuity**: `BttBundle` holds at the concrete W11 start. -/
theorem bttBundle_witness (real : Type) [SailReal real] :
    BttBundle real IsaWitness.Release.Export.FormInventory.fullInventory (seeReset st) := by
  rw [CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st]
  obtain ⟨c, acc, run, good, ls⟩ := fetch
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory st c acc :=
    ⟨chip, maintained, code good ls, run⟩
  have H := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have word (alt : Alt)
      (halt : alt ∈ (translate c (memOf st) (accessOf acc true) st.regs._PC).alts)
      (pa a g p) (hok : alt.outcome = .ok pa a g p) :
      readWordLE (applyUpdate c.ee st.mem alt.update) pa = 0x91000000#32 := by
    obtain ⟨upd, _, _, _, out⟩ := good alt halt
    cases out.symm.trans hok
    rw [upd]; exact readCode
  have wr : WitnessedRetry IsaWitness.Release.Export.FormInventory.fullInventory st c acc := by
    intro alt halt pa a g p hok f0 f _ hab
    rw [word alt halt pa a g p hok] at hab
    have hm := List.find?_some hab
    simp only [Bool.and_eq_true] at hm
    exact List.all_eq_true.1 CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.retry_ok f
      (List.mem_filter.2 ⟨List.mem_of_find?_eq_some hab, hm.2⟩)
  have hword := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.word_of_start start
  have rs := IsaWitness.Release.Export.Memory.Translation.Scope357.runScope_of_word357S real _ st H.invCanon hword
  exact ⟨c, acc, H, cfgScope, wr, rs⟩

end CertiFFI.Card.Rules.Release.Export.BttKeep
