/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memset
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memcpy

/-! The zero-count exits of `__wrap_memset`, `__wrap_memcpy` and `__wrap_memmove`: `cbz x2`
is taken and the function returns after two instructions with nothing written. -/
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

namespace Memset.Zero

/-- Entry, then the `ret` at word 5. -/
def table (e : Ent) : Table where
  len := 2
  pc := fun k => if k = 0 then e.entry else if k = 1 then e.entry + 20#64 else e.g0[30]
  word := fun k => if k = 0 then 0xb40000a2#32 else 0xd65f03c0#32
  gpr := fun _ => e.g0
  sp := fun _ => e.sp
  view := fun _ => e.V
  region := Memset.Region e
  writes := fun _ => False
  ret := e.g0[30]
  test := fun _ _ => True

/-- Entry facts for a zero count. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  count : e.g0[2] = 0#64
  entryLow : e.entry.toNat + 24 ≤ 2^55
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

variable {e : Ent} {s₀ : State}

theorem target : Table.destination e.entry (5#19) = e.entry + 20#64 := by
  unfold Table.destination
  exact congrArg _ (by decide +kernel)

/-- `cbz x2, ret`: taken. -/
theorem pre0 (ok : Ok e s₀) : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xb40000a2#32 := rfl
  have lo := ok.entryLow
  walk_branch_at ok.valid, 0xb40000a2, hw, (show 0 + 1 < 2 by decide)
  · show (Table.destination e.entry (5#19)).toNat < _
    rw [target]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 e.g0[2]) = true
      then Table.destination e.entry (5#19) else _) = e.entry + 20#64
    rw [BitVec.setWidth_eq, ok.count, target]
    rfl
  · rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- With a zero count the function returns after two instructions; every low byte reads as
at entry and `x0` is unchanged. -/
theorem returned (ok : Ok e s₀) : ∃ t, (table e).Returned s₀ t ∧
    (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw : (table e).word 1 = 0xd65f03c0#32 := rfl
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 1) rfl ok.site (pre0 ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) rfl rfl rfl rfl rfl
    (fun _ => trivial)
  refine ⟨t,ret,fun q hq => row.view q hq,?_⟩
  rw [row.gpr]
  rfl

end Memset.Zero

namespace Memcpy.Zero

/-- Entry, then the `ret` at word 6. -/
def table (e : Ent) : Table where
  len := 2
  pc := fun k => if k = 0 then e.entry else if k = 1 then e.entry + 24#64 else e.g0[30]
  word := fun k => if k = 0 then 0xb40000c2#32 else 0xd65f03c0#32
  gpr := fun _ => e.g0
  sp := fun _ => e.sp
  view := fun _ => e.V
  region := Memcpy.Region e
  writes := fun _ => False
  ret := e.g0[30]
  test := fun _ _ => True

/-- Entry facts for a zero count. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  count : e.g0[2] = 0#64
  entryLow : e.entry.toNat + 28 ≤ 2^55
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

variable {e : Ent} {s₀ : State}

theorem target : Table.destination e.entry (6#19) = e.entry + 24#64 := by
  unfold Table.destination
  exact congrArg _ (by decide +kernel)

/-- `cbz x2, ret`: taken. -/
theorem pre0 (ok : Ok e s₀) : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xb40000c2#32 := rfl
  have lo := ok.entryLow
  walk_branch_at ok.valid, 0xb40000c2, hw, (show 0 + 1 < 2 by decide)
  · show (Table.destination e.entry (6#19)).toNat < _
    rw [target]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 e.g0[2]) = true
      then Table.destination e.entry (6#19) else _) = e.entry + 24#64
    rw [BitVec.setWidth_eq, ok.count, target]
    rfl
  · rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- With a zero count the function returns after two instructions; every low byte reads as
at entry and `x0` is unchanged. -/
theorem returned (ok : Ok e s₀) : ∃ t, (table e).Returned s₀ t ∧
    (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw : (table e).word 1 = 0xd65f03c0#32 := rfl
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 1) rfl ok.site (pre0 ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) rfl rfl rfl rfl rfl
    (fun _ => trivial)
  refine ⟨t,ret,fun q hq => row.view q hq,?_⟩
  rw [row.gpr]
  rfl

end Memcpy.Zero

namespace Memmove.Zero

/-- Entry, then the `ret` at word 12. -/
def table (e : Ent) : Table where
  len := 2
  pc := fun k => if k = 0 then e.entry else if k = 1 then e.entry + 48#64 else e.g0[30]
  word := fun k => if k = 0 then 0xb4000182#32 else 0xd65f03c0#32
  gpr := fun _ => e.g0
  sp := fun _ => e.sp
  view := fun _ => e.V
  region := e.Region
  writes := fun _ => False
  ret := e.g0[30]
  test := fun _ _ => True

/-- Entry facts for a zero count. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  count : e.g0[2] = 0#64
  entryLow : e.entry.toNat + 84 ≤ 2^55
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

variable {e : Ent} {s₀ : State}

theorem target : Table.destination e.entry (12#19) = e.entry + 48#64 := by
  unfold Table.destination
  exact congrArg _ (by decide +kernel)

/-- `cbz x2, ret`: taken. -/
theorem pre0 (ok : Ok e s₀) : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xb4000182#32 := rfl
  have lo := ok.entryLow
  walk_branch_at ok.valid, 0xb4000182, hw, (show 0 + 1 < 2 by decide)
  · show (Table.destination e.entry (12#19)).toNat < _
    rw [target]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 e.g0[2]) = true
      then Table.destination e.entry (12#19) else _) = e.entry + 48#64
    rw [BitVec.setWidth_eq, ok.count, target]
    rfl
  · rfl
  · rfl
  · rfl
  · exact fun _ => trivial

/-- With a zero count the function returns after two instructions; every low byte reads as
at entry and `x0` is unchanged. -/
theorem returned (ok : Ok e s₀) : ∃ t, (table e).Returned s₀ t ∧
    (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) ∧ t.regs.gpr[0] = e.dst := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw : (table e).word 1 = 0xd65f03c0#32 := rfl
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 1) rfl ok.site (pre0 ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) rfl rfl rfl rfl rfl
    (fun _ => trivial)
  refine ⟨t,ret,fun q hq => row.view q hq,?_⟩
  rw [row.gpr]
  rfl

end Memmove.Zero

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc
end
