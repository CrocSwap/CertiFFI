/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.BumpAlloc
public import CertiFFI.Programs.Signer.Interface.Facts

/-!
# D2975 `BumpAllocV3`: concrete `BumpAllocReloc` instantiation for `signer-v3.elf` (`1d24712c`)

Binds `BumpAllocDefs.BumpAllocReloc` to the exact `-fPIE` relocated words of
`lean_alloc_small_object_core` (`Facts.allocSmall = 0x120dd4`, `Facts.arena.bump = 0x419008`,
`Facts.arena.base = 0x41a000`) in the batched `signer-v3.elf` re-image.
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms.AddressRelative
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.Forms.Impl.Forms.LoadStore
open CertiFFI.Programs.Signer.Facts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem v3Reloc_ok :
    ([Adrp.data.encode ⟨1#2, 0xbe#19, 5#5⟩,
      LdrImmU.encode ⟨1#1, 0#12, 5#5, 4#5⟩,
      Adrp.data.encode ⟨2#2, 0xbe#19, 1#5⟩,
      Add.data.encode ⟨1#1, 1#5, 1#5, 0#12, 0#1⟩,
      StrImmU.encode ⟨1#1, 0#12, 5#5, 2#5⟩] : List (BitVec 32)).all
      (fun w => wordContinuesOk w && CardNoRetry.NonRaiserWord w) = true := by
  decide +kernel

/-- Exact `-fPIE` relocation bundle of `lean_alloc_small_object_core` in `signer-v3.elf` (`1d24712c`):
`adrp x5, +0x2f9000` (`0xb00017c5`), `ldr x4, [x5, #0]` (`0xf94000a4`),
`adrp x1, +0x2fa000` (`0xd00017c1`), `add x1, x1, #0` (`0x91000021`),
`str x2, [x5, #0]` (`0xf90000a2`). -/
def v3BumpAllocReloc : BumpAllocReloc where
  bumpAdrp  := ⟨1#2, 0xbe#19, 5#5⟩
  bumpOff   := 0#12
  arenaAdrp := ⟨2#2, 0xbe#19, 1#5⟩
  arenaOff  := 0#12
  bumpRd  := by decide
  arenaRd := by decide
  w1_cf   := by decide +kernel
  w1_ok   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).1
  w1_nr   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).2
  w5_cf   := by decide +kernel
  w5_ok   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).1
  w5_nr   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).2
  w13_cf  := by decide +kernel
  w13_ok  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).1
  w13_nr  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).2
  w14_cf  := by decide +kernel
  w14_ok  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).1
  w14_nr  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).2
  w17_cf  := by decide +kernel
  w17_ok  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).1
  w17_nr  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp v3Reloc_ok _ (by simp))).2

/-- Concrete word & address binding check against `Facts`: `v3BumpAllocReloc` produces the exact
relocated words and target addresses in `signer-v3.elf` (`1d24712c`). -/
theorem v3BumpAllocReloc_matches_elf :
    Adrp.data.encode v3BumpAllocReloc.bumpAdrp = 0xb00017c5#32 ∧
    Adrp.data.encode v3BumpAllocReloc.arenaAdrp = 0xd00017c1#32 ∧
    bumpVarAddr v3BumpAllocReloc (BitVec.ofNat 64 Facts.allocSmall) = BitVec.ofNat 64 Facts.arena.bump ∧
    arenaBaseAddr v3BumpAllocReloc (BitVec.ofNat 64 Facts.allocSmall) =
      BitVec.ofNat 64 Facts.arena.base := by
  dsimp only [v3BumpAllocReloc, bumpVarAddr, bumpPageAddr, arenaBaseAddr, arenaPageAddr, bumpAllocPC, Facts.allocSmall, Facts.arena.bump, Facts.arena.base]
  decide +kernel

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
