module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4.R1
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4.R2
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4.R3
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4.R4
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4.R5
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Walk.CallFrames

/-! **`cen4`** (CT0 O13a): every non-LDP word of the card (the 30 register words, `cen4_reg`,
and the return word, `cen4_ret`) avoids the four GIC/SPE locations of `WalkBase` that are in
`Mem_read`'s OK frame (`CT0CenLocs.g4Locs`), together with `Hav`'s lists. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_ret)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.SvebM1b

/-- Register words: index `k < 34`, not an LDP. -/
theorem cen4_reg : ∀ k : Nat, k + 1 < 35 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 12 ∧ k ≠ 15 →
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      (rebuildAvoid ++ btLocs ++ CT0CenLocs.g4Locs) (words k) := by
  intro k ⟨hk, h0, h1, h12, h15⟩
  exact match k, hk, h0 with
  | 2, _, _ => cen4_word2
  | 3, _, _ => cen4_word3
  | 4, _, _ => cen4_word4
  | 5, _, _ => cen4_word5
  | 6, _, _ => cen4_word6
  | 7, _, _ => cen4_word7
  | 8, _, _ => cen4_word8
  | 9, _, _ => cen4_word9
  | 10, _, _ => cen4_word10
  | 11, _, _ => cen4_word11
  | 13, _, _ => cen4_word13
  | 14, _, _ => cen4_word4
  | 16, _, _ => cen4_word16
  | 17, _, _ => cen4_word17
  | 18, _, _ => cen4_word18
  | 19, _, _ => cen4_word19
  | 20, _, _ => cen4_word20
  | 21, _, _ => cen4_word21
  | 22, _, _ => cen4_word22
  | 23, _, _ => cen4_word23
  | 24, _, _ => cen4_word24
  | 25, _, _ => cen4_word25
  | 26, _, _ => cen4_word26
  | 27, _, _ => cen4_word27
  | 28, _, _ => cen4_word20
  | 29, _, _ => cen4_word21
  | 30, _, _ => cen4_word30
  | 31, _, _ => cen4_word23
  | 32, _, _ => cen4_word7
  | 33, _, _ => cen4_word33
  | 0, _, h => absurd rfl h
  | 1, _, _ => absurd rfl h1
  | 12, _, _ => absurd rfl h12
  | 15, _, _ => absurd rfl h15
  | _ + 34, hk, _ => absurd hk (by omega)

theorem cen4_ret : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (rebuildAvoid ++ CT0CenLocs.g4Locs) (words 34) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.Cen4
