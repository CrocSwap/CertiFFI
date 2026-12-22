/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Walk.EnvelopeSys

/-! Requirements at a particular visit. A byte window provides memory
permissions even at odd offsets. Alignment is a separate obligation. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
set_option autoImplicit false

structure Site where
  env : Env
  entry : State
  current : State
  steps : Nat
  pc : BitVec 64
  run : SysRun env steps entry current
  cursor : At env pc current

inductive Req where
  | reached (pc : BitVec 64)
  | frame (depth : Nat)
  | window (addr : BitVec 64) (size : Nat)
  | normal (addr : BitVec 64) (size : Nat)
  | aligned (addr : BitVec 64) (width : Nat)
  | controls (dit ssbs : BitVec 1) (btype : BitVec 2)

def Holds (v : Site) : Req → Prop
  | .reached pc => At v.env pc v.current
  | .frame depth => depth ≤ v.current.regs.SP_EL0.toNat ∧
      ByteBudget v.env v.current (v.current.regs.SP_EL0 - BitVec.ofNat 64 depth) depth
  | .window p n => WriteNormalOK v.env v.current p n
  | .normal p n => p.toNat + n ≤ 2^55 ∧
      ∀ j < n, NormalLeaf (seeReset v.current) (p + BitVec.ofNat 64 j)
  | .aligned p n => 0 < n ∧ p.toNat % n = 0
  | .controls d s b => v.current.regs.PSTATE.DIT = d ∧ v.current.regs.PSTATE.SSBS = s ∧
      v.current.regs.PSTATE.BTYPE = b

namespace Site
variable (v : Site) {base : BitVec 64} {size : Nat}

theorem reached : Holds v (.reached v.pc) := v.cursor

theorem window (h : ByteBudget v.env v.entry base size) (off len : Nat)
    (fit : off + len ≤ size) :
    Holds v (.window (base + BitVec.ofNat 64 off) len) :=
  (h.carry v.run.walk).write off len fit

/-- Project only the low-address bound and normal memory attributes.
No byte contents, alignment, or successful load are inferred. -/
theorem normalOfWindow {addr : BitVec 64} {n : Nat}
    (w : Holds v (.window addr n)) : Holds v (.normal addr n) :=
  ⟨w.access.low,w.normal⟩

theorem normal (h : ByteBudget v.env v.entry base size) (off len : Nat)
    (fit : off + len ≤ size) :
    Holds v (.normal (base + BitVec.ofNat 64 off) len) :=
  v.normalOfWindow (v.window h off len fit)

/-- Read-only spans outside the writable stack can use their entry mapping. -/
theorem normalOfEntry {addr : BitVec 64} {n : Nat}
    (low : addr.toNat + n ≤ 2^55)
    (mapped : ∀ j < n, NormalLeaf (seeReset v.entry) (addr + BitVec.ofNat 64 j)) :
    Holds v (.normal addr n) :=
  ⟨low,fun j hj => v.run.walk.normal (mapped j hj)⟩

theorem frame (h : ByteBudget v.env v.entry base size) (slot depth : Nat)
    (sp : v.current.regs.SP_EL0 = base + BitVec.ofNat 64 (16 * slot + depth))
    (fit : 16 * slot + depth ≤ size) : Holds v (.frame depth) := by
  have low := h.low
  have addr : (base + BitVec.ofNat 64 (16 * slot + depth)).toNat =
      base.toNat + (16 * slot + depth) := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have bot : v.current.regs.SP_EL0 - BitVec.ofNat 64 depth =
      base + BitVec.ofNat 64 (16 * slot) := by
    rw [sp,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]
  change depth ≤ v.current.regs.SP_EL0.toNat ∧ _
  refine ⟨by rw [sp,addr]; omega,?_⟩
  rw [bot]
  exact (h.carry v.run.walk).slice slot depth fit

/-- A verifier payload five bytes past an aligned base cannot be fed
to a rule requiring eight-byte alignment. -/
theorem rejectOffsetFive {p : BitVec 64} (aligned : p.toNat % 16 = 0) :
    ¬ Holds v (.aligned (p + 5#64) 8) := by
  intro h
  have eq : (p + 5#64).toNat % 8 = 0 := h.2
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
  omega

end Site
end CertiFFI.Card.Entry
end
