/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Zero

/-! The equal-pointers exit of `__wrap_memmove`: with a nonzero count and `dst = src`, `b.eq`
is taken and the function returns after four instructions with nothing written. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Memmove.Same

/-- `cbz`, `cmp`, `b.eq`, then the `ret` at word 12. -/
def table (e : Ent) : Table where
  len := 4
  pc := fun k => if k = 0 then e.entry else if k = 1 then e.entry + 4#64
    else if k = 2 then e.entry + 8#64 else if k = 3 then e.entry + 48#64 else e.g0[30]
  word := fun k => if k = 0 then 0xb4000182#32 else if k = 1 then 0xeb01001f#32
    else if k = 2 then 0x54000140#32 else 0xd65f03c0#32
  gpr := fun _ => e.g0
  sp := fun _ => e.sp
  view := fun _ => e.V
  region := e.Region
  writes := fun _ => False
  ret := e.g0[30]
  test := fun k t => k = 2 → t.regs.PSTATE.Z = 1#1

/-- Entry facts for a nonzero count with equal pointers. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  nonzero : e.g0[2] ≠ 0#64
  same : e.g0[0] = e.g0[1]
  entryLow : e.entry.toNat + 84 ≤ 2^55
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

variable {e : Ent} {s₀ : State}

/-- `cbz x2, ret`: not taken. -/
theorem pre0 (ok : Ok e s₀) : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xb4000182#32 := rfl
  have lo := ok.entryLow
  walk_branch_at ok.valid, 0xb4000182, hw, (show 0 + 1 < 4 by decide)
  · show (Table.destination e.entry (12#19)).toNat < _
    rw [Memmove.Zero.target]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 e.g0[2]) = true
      then Table.destination e.entry (12#19) else _) = e.entry + 4#64
    rw [BitVec.setWidth_eq]
    change (if (e.g0[2] == 0#64) = true then _ else _) = _
    have ne : (e.g0[2] == 0#64) = false := beq_false_of_ne ok.nonzero
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl
  · rfl
  · rfl
  · exact fun _ c => absurd c (by decide)

/-- `cmp x0, x1`: equal. -/
theorem pre1 (ok : Ok e s₀) : (table e).Block s₀ 1 1 := by
  have hw : (table e).word 1 = 0xeb01001f#32 := rfl
  walk_reg_at ok.valid, 0xeb01001f, hw, (show 1 + 1 < 4 by decide)
  · show e.entry + 4#64 + 4#64 = e.entry + 8#64
    bv_omega
  · rw [Vector.setIfInBounds_eq_of_size_le (by decide)]
    rfl
  · rfl
  · rfl
  · intro u fl _
    have g1 : (table e).gpr 1 = e.g0 := rfl
    rw [g1, cmpFlags, ok.same] at fl
    exact fl.2.1.trans (Lower.subsSame _)

/-- `b.eq ret`: taken. -/
theorem pre2 (ok : Ok e s₀) : (table e).Block s₀ 2 1 := by
  have hw : (table e).word 2 = 0x54000140#32 := rfl
  have lo := ok.entryLow
  walk_branch_at ok.valid, 0x54000140, hw, (show 2 + 1 < 4 by decide)
  · show (Table.destination (e.entry + 8#64) (10#19)).toNat < _
    rw [dest (e := e) 8#64 48#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    have z : s.regs.PSTATE.Z = 1#1 := h.test rfl
    show (if IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true then
      Table.destination (e.entry + 8#64) (10#19) else _) = e.entry + 48#64
    rw [Lower.eqTaken _ z]
    simp only [↓reduceIte]
    exact dest (e := e) 8#64 48#64 _ (by decide +kernel)
  · rfl
  · rfl
  · rfl
  · exact fun _ c => absurd c (by decide)

/-- With a nonzero count and `dst = src` the function returns after four instructions; every
low byte reads as at entry and `x0` is unchanged. -/
theorem returned (ok : Ok e s₀) : ∃ t, (table e).Returned s₀ t ∧
    (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw : (table e).word 3 = 0xd65f03c0#32 := rfl
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 3) rfl ok.site
    (((pre0 ok).append (pre1 ok)).append (pre2 ok)) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) rfl rfl rfl rfl rfl
    (fun _ c => absurd c (show ¬ (4 : Nat) = 2 by decide))
  refine ⟨t,ret,fun q hq => row.view q hq,?_⟩
  rw [row.gpr]
  rfl

end Memmove.Same

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc
end
