module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.R1
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.R2
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.R3
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.R4
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.R5
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.Ldp
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav.Ret
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Walk.CallFrames

/-! **`hav`** (card v2): the rebuild + BTYPE-carry avoid obligation of every body word, at
`fullInventory`. Register words: `hav_reg` (Hav/R1..R5). The LDP words (indices 0, 1, 12, 15):
`SvebM1b.formAvoidsOkPL_mem` with the userPcall memory adapters. `hav_all` is
`card_stepSafeR`'s `hav` at `inv := fullInventory`. The return word (index 34) avoids
`rebuildAvoid` only (it writes the BTYPE locations): `hav_ret` (`SvebM1b.formAvoidsOkPL_ret`), for
`next_agree` across the RET cycle. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.SvebM1b

/-- Register words: index `k < 34`, not an LDP. -/
theorem hav_reg : ∀ k : Nat, k + 1 < 35 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 12 ∧ k ≠ 15 →
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      (rebuildAvoid ++ btLocs) (words k) := by
  intro k ⟨hk, h0, h1, h12, h15⟩
  exact match k, hk, h0 with
  | 2, _, _ => hav_word2
  | 3, _, _ => hav_word3
  | 4, _, _ => hav_word4
  | 5, _, _ => hav_word5
  | 6, _, _ => hav_word6
  | 7, _, _ => hav_word7
  | 8, _, _ => hav_word8
  | 9, _, _ => hav_word9
  | 10, _, _ => hav_word10
  | 11, _, _ => hav_word11
  | 13, _, _ => hav_word13
  | 14, _, _ => hav_word4
  | 16, _, _ => hav_word16
  | 17, _, _ => hav_word17
  | 18, _, _ => hav_word18
  | 19, _, _ => hav_word19
  | 20, _, _ => hav_word20
  | 21, _, _ => hav_word21
  | 22, _, _ => hav_word22
  | 23, _, _ => hav_word23
  | 24, _, _ => hav_word24
  | 25, _, _ => hav_word25
  | 26, _, _ => hav_word26
  | 27, _, _ => hav_word27
  | 28, _, _ => hav_word20
  | 29, _, _ => hav_word21
  | 30, _, _ => hav_word30
  | 31, _, _ => hav_word23
  | 32, _, _ => hav_word7
  | 33, _, _ => hav_word33
  | 0, _, h => absurd rfl h
  | 1, _, _ => absurd rfl h1
  | 12, _, _ => absurd rfl h12
  | 15, _, _ => absurd rfl h15
  | _ + 34, hk, _ => absurd hk (by omega)

/-- **`hav` at every body word.** -/
theorem hav_all [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] :
    ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
        (rebuildAvoid ++ btLocs) (words k) := by
  intro k hk
  by_cases h0 : k = 0
  · subst h0; exact hav_word0
  by_cases h1 : k = 1
  · subst h1; exact hav_word1
  by_cases h12 : k = 12
  · subst h12; exact hav_word12
  by_cases h15 : k = 15
  · subst h15; exact hav_word15
  exact hav_reg k ⟨hk, h0, h1, h12, h15⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.Hav
