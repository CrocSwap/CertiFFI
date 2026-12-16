module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import CertiFFI.Generic.Card.LessThanBit.Hav.R1
public import CertiFFI.Generic.Card.LessThanBit.Hav.R2
public import CertiFFI.Generic.Card.LessThanBit.Hav.R3
public import CertiFFI.Generic.Card.LessThanBit.Hav.R4
public import CertiFFI.Generic.Card.LessThanBit.Hav.R5

/-! **`hav` at the register words** (card v2): the rebuild + BTYPE-carry avoid obligation of
every non-LDP body word, at `fullInventory`. The LDP words (indices 0, 1, 12, 15) need the
userPcall read adapter (`MemReadCallOk`) and stay open here. -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Hav
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.SvebM1b

/-- Register words: index `k < 34`, not an LDP. -/
def RegIdx (k : Nat) : Prop := k + 1 < 35 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 12 ∧ k ≠ 15

theorem hav_reg : ∀ k : Nat, RegIdx k →
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs) (words k) := by
  intro k ⟨hk, h0, h1, h12, h15⟩
  exact match k, hk, h0 with
  | 2, _, _ => hav_0xaa29010c
  | 3, _, _ => hav_0xcb08012d
  | 4, _, _ => hav_0x8a290108
  | 5, _, _ => hav_0x8a0c01a9
  | 6, _, _ => hav_0xaa2a016d
  | 7, _, _ => hav_0xaa080128
  | 8, _, _ => hav_0xcb0b0149
  | 9, _, _ => hav_0x8a2a016a
  | 10, _, _ => hav_0x8b88fd28
  | 11, _, _ => hav_0x8a0d012b
  | 13, _, _ => hav_0xaa0a016a
  | 14, _, _ => hav_0x8a290108
  | 16, _, _ => hav_0xaa080148
  | 17, _, _ => hav_0xcb0c01aa
  | 18, _, _ => hav_0xaa2d018b
  | 19, _, _ => hav_0x8a2d018c
  | 20, _, _ => hav_0x8b88fd48
  | 21, _, _ => hav_0x8a0b014b
  | 22, _, _ => hav_0xaa0c016b
  | 23, _, _ => hav_0x8a2a0108
  | 24, _, _ => hav_0xcb0901ca
  | 25, _, _ => hav_0xaa080168
  | 26, _, _ => hav_0xaa2e012b
  | 27, _, _ => hav_0x8a2e0129
  | 28, _, _ => hav_0x8b88fd48
  | 29, _, _ => hav_0x8a0b014b
  | 30, _, _ => hav_0xaa090169
  | 31, _, _ => hav_0x8a2a0108
  | 32, _, _ => hav_0xaa080128
  | 33, _, _ => hav_0xd37ffd00
  | 0, _, h => absurd rfl h
  | 1, _, _ => absurd rfl h1
  | 12, _, _ => absurd rfl h12
  | 15, _, _ => absurd rfl h15
  | _ + 34, hk, _ => absurd hk (by omega)

end CertiFFI.Generic.Card.LessThanBit.Hav
