module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import CertiFFI.Generic.Card.LessThanBit.Cen.R1
public import CertiFFI.Generic.Card.LessThanBit.Cen.R2
public import CertiFFI.Generic.Card.LessThanBit.Cen.R3
public import CertiFFI.Generic.Card.LessThanBit.Cen.R4
public import CertiFFI.Generic.Card.LessThanBit.Cen.R5
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid

/-! **`cen`** (CT0 O13a census): `Hav`'s avoid obligations with the CT0 walk baseline's 70
frame-clean locations (`CT0CenLocs.walkLocs`) added, at `fullInventory`. Register words:
`cen_reg` (Cen/R1..R5); LDP words (0, 1, 12, 15): `SvebM1b.formAvoidsOkPL_mem`, which needs the
list disjoint from `Mem_read`'s OK frame (so the five GIC/SPE locations are not in `walkLocs`);
the return word: `cen_ret`, over `rebuildAvoid ++ walkLocs`. -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Cen
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.SvebM1b

/-- Register words: index `k < 34`, not an LDP. -/
theorem cen_reg : ∀ k : Nat, k + 1 < 35 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 12 ∧ k ≠ 15 →
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) (words k) := by
  intro k ⟨hk, h0, h1, h12, h15⟩
  exact match k, hk, h0 with
  | 2, _, _ => cen_0xaa29010c
  | 3, _, _ => cen_0xcb08012d
  | 4, _, _ => cen_0x8a290108
  | 5, _, _ => cen_0x8a0c01a9
  | 6, _, _ => cen_0xaa2a016d
  | 7, _, _ => cen_0xaa080128
  | 8, _, _ => cen_0xcb0b0149
  | 9, _, _ => cen_0x8a2a016a
  | 10, _, _ => cen_0x8b88fd28
  | 11, _, _ => cen_0x8a0d012b
  | 13, _, _ => cen_0xaa0a016a
  | 14, _, _ => cen_0x8a290108
  | 16, _, _ => cen_0xaa080148
  | 17, _, _ => cen_0xcb0c01aa
  | 18, _, _ => cen_0xaa2d018b
  | 19, _, _ => cen_0x8a2d018c
  | 20, _, _ => cen_0x8b88fd48
  | 21, _, _ => cen_0x8a0b014b
  | 22, _, _ => cen_0xaa0c016b
  | 23, _, _ => cen_0x8a2a0108
  | 24, _, _ => cen_0xcb0901ca
  | 25, _, _ => cen_0xaa080168
  | 26, _, _ => cen_0xaa2e012b
  | 27, _, _ => cen_0x8a2e0129
  | 28, _, _ => cen_0x8b88fd48
  | 29, _, _ => cen_0x8a0b014b
  | 30, _, _ => cen_0xaa090169
  | 31, _, _ => cen_0x8a2a0108
  | 32, _, _ => cen_0xaa080128
  | 33, _, _ => cen_0xd37ffd00
  | 0, _, h => absurd rfl h
  | 1, _, _ => absurd rfl h1
  | 12, _, _ => absurd rfl h12
  | 15, _, _ => absurd rfl h15
  | _ + 34, hk, _ => absurd hk (by omega)

theorem cen_0xa940ac28 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0xa940ac28#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cen_0xa940a809 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0xa940a809#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cen_0xa941b80d [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0xa941b80d#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cen_0xa941a42c [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0xa941a42c#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`hav` at every body word.** -/
theorem cen_all [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] :
    ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
        (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) (words k) := by
  intro k hk
  by_cases h0 : k = 0
  · subst h0; exact cen_0xa940ac28
  by_cases h1 : k = 1
  · subst h1; exact cen_0xa940a809
  by_cases h12 : k = 12
  · subst h12; exact cen_0xa941b80d
  by_cases h15 : k = 15
  · subst h15; exact cen_0xa941a42c
  exact cen_reg k ⟨hk, h0, h1, h12, h15⟩

/-- **`hav` at the return word**, over `rebuildAvoid` (RET writes the BTYPE locations, so not
over `btLocs`). -/
theorem cen_ret : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ CT0CenLocs.walkLocs) (words 34) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CertiFFI.Generic.Card.LessThanBit.Cen
