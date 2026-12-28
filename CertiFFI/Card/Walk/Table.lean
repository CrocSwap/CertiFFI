/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Cursor
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.SvebUserFrameV1
public import CertiFFI.Card.Rules.Release.Export.KitMem

/-! A symbolic instruction schedule. Every field may depend on the input.
The table describes expected values only. A step must still produce a
machine successor and prove that it realizes the next row. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open S3RebuildCfg SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

abbrev Bytes := BitVec 64 → Option (BitVec 8)

def patch (V : Bytes) (a : BitVec 64) (n : Nat) (f : Nat → BitVec 8) : Bytes :=
  fun x => if (x - a).toNat < n then some (f (x - a).toNat) else V x

structure Table where
  len : Nat
  pc : Nat → BitVec 64
  word : Nat → BitVec 32
  gpr : Nat → Vector (BitVec 64) 31
  sp : Nat → BitVec 64
  view : Nat → Bytes
  region : BitVec 64 → Prop
  writes : BitVec 64 → Prop
  ret : BitVec 64
  test : Nat → State → Prop := fun _ _ => True

namespace Table
variable (a : Table)

def code : Text := fun p w => ∃ i < a.len, a.pc i = p ∧ a.word i = w

structure Valid : Prop where
  region : ∀ i < a.len, a.region (a.pc i)
  miss : ∀ i < a.len, a.pc i ≠ a.ret
  low : ∀ i < a.len, (a.pc i).toNat + 4 ≤ 2 ^ 55
  clear : ∀ i < a.len, ∀ j < 4, ¬ TagClosed a.writes (a.pc i + BitVec.ofNat 64 j)

structure Row (i : Nat) (s : State) : Prop where
  pc : s.regs._PC = a.pc i
  gpr : s.regs.gpr = a.gpr i
  sp : s.regs.SP_EL0 = a.sp i
  view : ∀ q, Untagged q → el0ReadByte? (seeReset s) q = a.view i q
  test : a.test i s

structure At (s₀ : State) (i : Nat) (s : State) : Prop extends Row a i s where
  cur : Cursor a.code s (a.pc i) (a.word i)
  walk : Walks (seeReset s₀) (seeReset s)
  agree : Agree rebuildLocs (seeReset s₀).regs (seeReset s).regs
  extra : ExtraKept s₀.regs s.regs

variable {a} {s : State} {i : Nat}

theorem entry (row : a.Row 0 s) (ready : Ready s (a.pc 0) (a.word 0))
    (sm : Small s) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (text : ∀ j < a.len, FetchAt s (a.pc j) (a.word j)) :
    a.At s 0 s := by
  refine ⟨row,⟨ready,sm,bt,sep,?_⟩,.refl _,IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _,extraKept_refl _⟩
  rintro _ _ ⟨j,hj,rfl,rfl⟩
  exact text j hj

theorem site (hi : i < a.len) : a.code (a.pc i) (a.word i) := ⟨i,hi,rfl,rfl⟩

theorem Valid.half (h : a.Valid) (hi : i < a.len) :
    (a.pc i).getLsbD 55 = false := by
  have e := h.low i hi
  exact (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by omega)).low

theorem Valid.safe (h : a.Valid) :
    ∀ p w, a.code p w → ∀ j < 4, let q := p + BitVec.ofNat 64 j
      q.getLsbD 55 = false ∧ ¬ TagClosed a.writes q := by
  rintro _ _ ⟨k,hk,rfl,rfl⟩ j hj
  refine ⟨IsaWitness.Release.Export.KitMem.Untagged.low (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_),h.clear k hk j hj⟩
  have e := h.low k hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- It suffices to rule out writes of the untagged code byte when the
write allowance contains only untagged addresses. -/
theorem clearOfUntagged {W : BitVec 64 → Prop} {q : BitVec 64}
    (bound : ∀ v, W v → Untagged v) (hq : Untagged q) (miss : ¬ W q) :
    ¬ TagClosed W q := by
  rintro ⟨v,hv,e⟩
  have h := bound v hv
  unfold Untagged at hq h
  have eq := (tagEq_iff_of_lt (x := q) (y := v) (by omega) (by omega)).mp e
  exact miss (eq.symm ▸ hv)

end Table
end CertiFFI.Card.Walk
end
