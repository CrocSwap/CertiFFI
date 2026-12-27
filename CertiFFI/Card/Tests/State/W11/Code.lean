/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Tests.State.W11.Fetch
public import IsaWitness.Release.Export.Retry

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
@[expose] public noncomputable section
open IsaWitness
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Std.Cycle.Proof

theorem readCode : readWordLE st.mem 0x20000 = 0x91000000#32 := by
  simp only [readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, lookup, in_ram]
  decide +kernel

theorem code {c : Translate.Cfg} {acc : AccessDescriptor} (ok : GoodCode c acc)
    (ls : featureAt st.regs .FEAT_LS64 = false) :
    WordPremises357S fullInventory fullInventory st c acc := by
  have wordOf (alt : Alt) (halt : alt ∈
      (translate c (memOf st) (accessOf acc true) st.regs._PC).alts)
      (pa a g p) (hok : alt.outcome = .ok pa a g p) :
      readWordLE (applyUpdate c.ee st.mem alt.update) pa = 0x91000000#32 := by
    obtain ⟨upd, _, _, _, out⟩ := ok alt halt
    cases out.symm.trans hok
    rw [upd]; exact readCode
  have cl : classifyForm 0x91000000#32 =
      some .add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate := by
    decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun h => by rw [ls] at h; contradiction, fun _ _ h => h⟩, ?_⟩
  all_goals
    intro alt halt pa a g p hok
    rw [wordOf alt halt pa a g p hok]
  · intro f hf
    rw [cl] at hf
    cases hf
    decide +kernel
  · rw [cl]; exact nofun
  · decide +kernel
  · decide +kernel
  · intro h; cases h
  · exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩

end CertiFFI.Card.Tests.State.W11
