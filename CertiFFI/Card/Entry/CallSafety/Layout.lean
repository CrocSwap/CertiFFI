/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Retired

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.Listing
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

/-- The base belongs to this listing. Identical object offsets in different
units need not name the same loaded address. -/
def pc (base : BitVec 64) (t : Listing.Text) (i : Nat) :=
  base + t.entry + BitVec.ofNat 64 (4 * i)

/-- Coverage of all instructions, including the last one. Width is the
access-plan alignment, independent of the instruction's transfer length. -/
structure Placed (plan : AccessPlan) (E : Env) (base : BitVec 64) (t : Listing.Text)
    (width : Nat → Nat) : Prop where
  code : ∀ i < t.count, E.code (pc base t i) (t.words i)
  planAt : ∀ i < t.count, plan (pc base t i) = some (t.op i, width i)
  positive : ∀ i < t.count, 0 < width i
  valid : ∀ i < t.count, t.ValidAt i

variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
  {i : Nat}

theorem Placed.fetch (h : Placed plan E base t width) (hi : i < t.count) :
    ∃ w, E.code (pc base t i) w := ⟨_, h.code i hi⟩

theorem Placed.start (h : Placed plan E base t width) (live : 0 < t.count) :
    ∃ w, E.code (base + t.entry) w := by
  simpa [pc] using h.fetch live

theorem Placed.resume (h : Placed plan E base t width) (hi : i+1 < t.count) :
    ∃ w, E.code (pc base t i + 4#64) w := by
  have next : pc base t (i+1) = pc base t i + 4#64 := by
    unfold pc
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [← next]
  exact h.fetch hi

theorem Placed.instruction (h : Placed plan E base t width) (hi : i < t.count)
    {op : Op} (eq : t.op i = op) :
    E.code (pc base t i) op.encode ∧ plan (pc base t i) = some (op, width i) := by
  subst op
  rw [(h.valid i hi).encoded]
  exact ⟨h.code i hi, h.planAt i hi⟩

/-- A call is checked at its own PC. Its child may live in a different unit. -/
structure Direct (base : BitVec 64) (t : Listing.Text) (i : Nat) (imm : BitVec 26)
    (target : BitVec 64) : Prop where
  fits : i + 1 < t.count
  op : t.op i = .bl imm
  dest : Table.destination (pc base t i) imm = target

theorem Placed.call (h : Placed plan E base t width) {imm : BitVec 26} {target : BitVec 64}
    (d : Direct base t i imm target) :
    E.code (pc base t i) (Branch.BL.encode imm) ∧
    plan (pc base t i) = some (.bl imm, width i) ∧
    Table.destination (pc base t i) imm = target ∧
    ∃ w, E.code (pc base t i + 4#64) w := by
  obtain ⟨code, row⟩ := h.instruction (Nat.lt_trans (Nat.lt_succ_self i) d.fits) d.op
  exact ⟨code, row, d.dest, h.resume d.fits⟩

/-- ADRP followed by unshifted ADD on the same X register. The sign bit
belongs to the full page displacement, before shifting by twelve. -/
structure AddressPair where
  lo : BitVec 2
  hi : BitVec 19
  offset : BitVec 12
  reg : BitVec 5

def AddressPair.target (a : AddressPair) (atPC : BitVec 64) : BitVec 64 :=
  (atPC &&& 0xfffffffffffff000#64) + ((a.hi +++ a.lo).signExtend 64 <<< 12) +
    a.offset.zeroExtend 64

structure AddressPair.At (a : AddressPair) (base : BitVec 64) (t : Listing.Text) (i : Nat)
    (addr : BitVec 64) : Prop where
  fits : i + 1 < t.count
  gpr : a.reg ≠ 31#5
  page : t.op i = .adrp ⟨a.lo, a.hi, a.reg⟩
  add : t.op (i+1) = .addImm ⟨1, a.reg, a.reg, a.offset, 0⟩
  resolved : a.target (pc base t i) = addr

theorem Placed.pair (h : Placed plan E base t width) {a : AddressPair} {addr : BitVec 64}
    (p : a.At base t i addr) :
    E.code (pc base t i) (Op.adrp ⟨a.lo, a.hi, a.reg⟩).encode ∧
    E.code (pc base t (i+1)) (Op.addImm ⟨1, a.reg, a.reg, a.offset, 0⟩).encode ∧
    a.target (pc base t i) = addr :=
  ⟨(h.instruction (Nat.lt_trans (Nat.lt_succ_self i) p.fits) p.page).1,
   (h.instruction p.fits p.add).1, p.resolved⟩

end CertiFFI.Card.Entry.CallSafety.Layout
end
