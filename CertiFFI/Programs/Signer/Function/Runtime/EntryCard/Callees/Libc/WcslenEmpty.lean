/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Wcslen

/-! glibc `wcslen` on the empty string: the first character is zero. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.Empty
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Word order on this path. -/
def sidx : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 28 | 6 => 29 | 7 => 20 | _ => 21

/-- Registers: row `k + 1` is row `k` after instruction `k`. -/
def gprAt (e : Wc) : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 =>
    let p := gprAt e k
    match k with
    | 1 => p.setIfInBounds 2 p[0]
    | 2 => p.setIfInBounds 29 e.fp
    | 3 => p.setIfInBounds 0 (e.W 0)
    | 5 => p.setIfInBounds 0 0#64
    | 7 => (p.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
    | _ => p

def table (e : Wc) : Table where
  len := 9
  pc := fun k => if k < 9 then e.entry + BitVec.ofNat 64 (4 * sidx k) else e.g0[30]
  word := fun k => words (sidx k)
  gpr := gprAt e
  sp := fun k => if k = 0 then e.sp else if k < 8 then e.fp else e.sp
  view := fun k => if k = 0 then e.V else e.V1
  region := e.Region
  writes := e.foot
  ret := e.g0[30]
  test := fun _ _ => True

variable {e : Wc} {s₀ : State}

/-- Entry facts. -/
structure Ok (e : Wc) (s₀ : State) : Prop where
  valid : (table e).Valid
  zero : e.c 0 = 0#32
  chars : ∀ j < 4, e.V (e.src + BitVec.ofNat 64 j) = some ((e.c 0).extractLsb' (8 * j) 8)
  normal : ∀ j < 4, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.src + BitVec.ofNat 64 j)
  srcAligned : e.src.toNat % 4 = 0
  srcLow : e.src.toNat + 4 ≤ 2^55
  spLow : e.sp.toNat ≤ 2^55
  spRoom : 16 ≤ e.sp.toNat
  spAligned : e.sp.toNat % 16 = 0
  spOK : (e.sp != ArmFull.Functions.Align_bits e.sp 16) = false
  fpOK : (e.fp != ArmFull.Functions.Align_bits e.fp 16) = false
  sep : e.src.toNat + 4 ≤ e.fp.toNat ∨ e.sp.toNat ≤ e.src.toNat
  frameStore : StoreAccess s₀ e.fp 16
  frameNormal : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.fp + BitVec.ofNat 64 j)
  entryLow : e.entry.toNat + 120 ≤ 2^55
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

theorem fpn (ok : Ok e s₀) : e.fp.toNat = e.sp.toNat - 16 := by
  have := ok.spRoom
  show (e.sp - 16#64).toNat = _
  bv_omega

section
variable (ok : Ok e s₀)
include ok

/-- `stp x29, x30, [sp, #-16]!`. -/
theorem r0 : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xa9bf7bfd#32 := rfl
  have store : (table e).WriteAt s₀ e.fp 16 := ⟨ok.frameStore, fun q h => h⟩
  walk_mem_at ok.valid, 0xa9bf7bfd, hw, (show 0 + 1 < 9 by decide), store
  · show e.sp + StpPre.offset ⟨1,126,30,31,29⟩ = e.sp - 16#64
    have o : StpPre.offset ⟨1,126,30,31,29⟩ = (-16#64) := by decide
    rw [o]
    bv_omega
  · exact fun _ => ok.spOK
  · unfold Mem.Store.isAligned
    rw [fpn ok]
    have := ok.spAligned
    have := ok.spRoom
    simp
    omega
  · show e.entry + BitVec.ofNat 64 (4 * 0) + 4#64 = e.entry + BitVec.ofNat 64 (4 * 1)
    bv_omega
  · rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- `mov x2, x0`. -/
theorem r1 : (table e).Block s₀ 1 1 := by
  have hw : (table e).word 1 = 0xaa0003e2#32 := rfl
  walk_reg_at ok.valid, 0xaa0003e2, hw, (show 1 + 1 < 9 by decide)
  · show e.entry + BitVec.ofNat 64 (4 * 1) + 4#64 = e.entry + BitVec.ofNat 64 (4 * 2)
    bv_omega
  · rw [copyX2]
    rfl
  · rfl
  · rfl
  · exact fun _ _ => trivial

/-- `mov x29, sp`. -/
theorem r2 : (table e).Block s₀ 2 1 := by
  have hw : (table e).word 2 = 0x910003fd#32 := rfl
  walk_reg_at ok.valid, 0x910003fd, hw, (show 2 + 1 < 9 by decide)
  · show e.entry + BitVec.ofNat 64 (4 * 2) + 4#64 = e.entry + BitVec.ofNat 64 (4 * 3)
    bv_omega
  · show ((table e).gpr 2).setIfInBounds 29 (e.fp + 0#64) = (table e).gpr 3
    rw [BitVec.add_zero]
    rfl
  · rfl
  · rfl
  · exact fun _ _ => trivial

/-- `ldr w0, [x0]`. -/
theorem r3 : (table e).Block s₀ 3 1 := by
  have hw : (table e).word 3 = 0xb9400000#32 := rfl
  have sl := ok.srcLow
  have sr := ok.spRoom
  have sw := ok.spLow
  have f := fpn ok
  have read : (table e).ReadAt s₀ 3 e.src 4 (e.c 0) := by
    refine ⟨?_,ok.normal,by omega⟩
    intro j hj
    show e.V1 _ = _
    unfold Wc.V1 patch
    have ne : ¬ (e.src + BitVec.ofNat 64 j - e.fp).toNat < 16 := by
      rcases ok.sep with s | s <;> bv_omega
    simp only [ne, ↓reduceIte]
    exact ok.chars j hj
  walk_mem_at ok.valid, 0xb9400000, hw, (show 3 + 1 < 9 by decide), read
  · have o : LdrImmU.offset ⟨0,0,0,0⟩ = 0#64 := by decide
    have b : (table e).base 3 (0#5) = e.src := by
      show rd64G 0 (gprAt e 3) = _
      simp [rd64G, gprAt]
    rw [o, BitVec.add_zero]
    exact b
  · show Mem.Store.isAligned e.src 4 = true
    unfold Mem.Store.isAligned
    have := ok.srcAligned
    simp
    omega
  · show e.entry + BitVec.ofNat 64 (4 * 3) + 4#64 = e.entry + BitVec.ofNat 64 (4 * 4)
    bv_omega
  · show ((table e).gpr 3).setIfInBounds 0 (e.W 0) = (table e).gpr 4
    rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- `cbz w0, …`: the first character is zero. -/
theorem r4 : (table e).Block s₀ 4 1 := by
  have hw : (table e).word 4 = 0x34000300#32 := rfl
  have lo := ok.entryLow
  have pk : (table e).pc 4 = e.entry + 16#64 := rfl
  have d : Table.destination ((table e).pc 4) (24 : BitVec 19) = e.entry + 112#64 := by
    rw [pk, destE 16#64 112#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000300, hw, (show 4 + 1 < 9 by decide)
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr 4)[0]) = true then _
      else _) = (table e).pc 5
    have g : ((table e).gpr 4)[0] = e.W 0 := by
      show (gprAt e 4)[0] = _
      simp [gprAt]
    rw [g, W_low]
    change (if (e.c 0 == 0#32) = true then _ else _) = _
    rw [ok.zero]
    simp only [BEq.rfl, ↓reduceIte]
    rw [d]
    rfl
  · rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- `mov x0, #0`. -/
theorem r5 : (table e).Block s₀ 5 1 := by
  have hw : (table e).word 5 = 0xd2800000#32 := rfl
  walk_movz_at ok.valid, 0xd2800000, hw, (show 5 + 1 < 9 by decide)
  · show e.entry + BitVec.ofNat 64 (4 * 28) + 4#64 = e.entry + BitVec.ofNat 64 (4 * 29)
    bv_omega
  · show ((table e).gpr 5).setIfInBounds 0 (moveWideG ArmFull.MoveWideOp.MoveWideOp_Z ⟨1,0,0,0⟩
      ((table e).gpr 5)) = (table e).gpr 6
    rw [movz0]
    rfl
  · rfl
  · rfl
  · exact fun _ _ => trivial

/-- `b` to the shared epilogue. -/
theorem r6 : (table e).Block s₀ 6 1 := by
  have hw : (table e).word 6 = 0x17fffff7#32 := rfl
  have lo := ok.entryLow
  have pk : (table e).pc 6 = e.entry + 116#64 := rfl
  have d : Table.destination ((table e).pc 6) (67108855 : BitVec 26) = e.entry + 80#64 := by
    rw [pk, destE 116#64 80#64 _ (by decide +kernel)]
  walk_jump_at ok.valid, 0x17fffff7, hw, (show 6 + 1 < 9 by decide)
  · rw [d]
    bv_omega
  · rw [d]
    rfl
  · rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- `ldp x29, x30, [sp], #16`. -/
theorem r7 : (table e).Block s₀ 7 1 := by
  have hw : (table e).word 7 = 0xa8c17bfd#32 := rfl
  have sw := ok.spLow
  have f := fpn ok
  have read : (table e).ReadAt s₀ 7 e.fp 16 (pair16 e.g0[29] e.g0[30]) := by
    refine ⟨?_,ok.frameNormal,by omega⟩
    intro j hj
    show e.V1 _ = _
    unfold Wc.V1 patch
    have a : (e.fp + BitVec.ofNat 64 j - e.fp).toNat = j := by bv_omega
    simp only [a, hj, ↓reduceIte]
  walk_mem_at ok.valid, 0xa8c17bfd, hw, (show 7 + 1 < 9 by decide), read
  · rfl
  · exact fun _ => ok.fpOK
  · show e.entry + BitVec.ofNat 64 (4 * 20) + 4#64 = e.entry + BitVec.ofNat 64 (4 * 21)
    bv_omega
  · rfl
  · show e.fp + LdpPost.offset ⟨1,2,30,31,29⟩ = e.sp
    have o : LdpPost.offset ⟨1,2,30,31,29⟩ = 16#64 := by decide
    rw [o]
    show e.sp - 16#64 + 16#64 = e.sp
    bv_omega
  · rfl
  · exact fun _ => trivial

/-- Everything before the return. -/
theorem front : (table e).Block s₀ 0 8 :=
  (((((((r0 ok).append (r1 ok)).append (r2 ok)).append (r3 ok)).append (r4 ok)).append
    (r5 ok)).append (r6 ok)).append (r7 ok)

/-- `wcslen` of a string whose first 32-bit character is zero returns `0` in `x0` after nine
instructions, with `x29`, `x30` and `sp` as at entry. The only bytes written are the 16 bytes
of its own frame below the entry `sp`: every other low (untagged) byte reads as at entry. It
reads the one character `src .. src + 3` and its own frame. -/
theorem length : ∃ t, (table e).Returned s₀ t ∧ t.regs.gpr[0] = 0#64 ∧
    t.regs.gpr[29] = e.g0[29] ∧ t.regs.gpr[30] = e.g0[30] ∧ t.regs.SP_EL0 = e.sp ∧
    ∀ q, Untagged q → ¬ (q - e.fp).toNat < 16 → el0ReadByte? (seeReset t) q = e.V q := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw : (table e).word 8 = 0xd65f03c0#32 := rfl
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 8) rfl ok.site (front ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl)
    (by show (gprAt e 8)[30] = e.g0[30]; simp [gprAt])
    rfl rfl rfl rfl (fun _ => trivial)
  refine ⟨t,ret,?_,?_,?_,?_,?_⟩
  · rw [row.gpr]
    show (gprAt e 9)[0] = _
    simp [gprAt]
  · rw [row.gpr]
    show (gprAt e 9)[29] = _
    simp [gprAt]
  · rw [row.gpr]
    show (gprAt e 9)[30] = _
    simp [gprAt]
  · rw [row.sp]
    rfl
  · intro q hq out
    rw [row.view q hq]
    show e.V1 q = _
    unfold Wc.V1 patch
    simp only [out, ↓reduceIte]

end

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.Empty
end
