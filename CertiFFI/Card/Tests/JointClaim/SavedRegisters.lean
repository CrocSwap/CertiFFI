/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.SavedRegisters
/-! The rules for saved registers on a small frame: 32 bytes, x29 and x30 at 0, x19 at 16, and 48 bytes below it for a called function. The states are written down here, not taken from a program.
In `whole` a wrong number is tried in front of the right one (`fail_if_success`): the two lines differ in this number only. -/
noncomputable section
namespace CertiFFI.Card.Tests.SavedRegisters
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.SavedRegisters CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export IsaWitness.Std
open IsaWitness.Release.Export.KitStp (stpLE)
set_option autoImplicit false
variable {E : Env} {s : State} {T : List Area} {os : List Obj} {V : Bytes}

def entry (s : State) (V : Bytes) : StateSnap := ⟨s.regs.gpr, s.regs.SP_EL0, none, V⟩
/-- `stp x29, x30, [sp, #-32]!` -/
def step0 (z : StateSnap) : StateSnap := ⟨z.g, z.sp - BitVec.ofNat 64 32, none, patch z.V (z.sp - BitVec.ofNat 64 32) 16 (fun i => (stpLE z.g[29] z.g[30]).extractLsb' (8 * i) 8)⟩
/-- `mov x29, sp` -/
def step1 (z : StateSnap) : StateSnap := ⟨z.g.setIfInBounds 29 z.sp, z.sp, z.fl, z.V⟩
/-- `str x19, [sp, #16]` -/
def step2 (z : StateSnap) : StateSnap := ⟨z.g, z.sp, z.fl, patch z.V (z.sp + BitVec.ofNat 64 16) 8 (fun i => z.g[19].extractLsb' (8 * i) 8)⟩
/-- `mov x19, x0` -/
def step3 (z : StateSnap) : StateSnap := ⟨z.g.setIfInBounds 19 z.g[0], z.sp, z.fl, z.V⟩
/-- `ldr x19, [sp, #16]`, when the value of entry is read -/
def step4 (s : State) (z : StateSnap) : StateSnap := ⟨z.g.setIfInBounds 19 s.regs.gpr[19], z.sp, z.fl, z.V⟩
/-- `ldp x29, x30, [sp], #32`, when the values of entry are read -/
def step5 (s : State) (z : StateSnap) : StateSnap := ⟨(z.g.setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30], z.sp + BitVec.ofNat 64 32, z.fl, z.V⟩

theorem whole (room : StackGiven (48 + 32) E s) (now : Now s T (stackObj s (48 + 32) :: os) V) :
    Back s (step5 s (step4 s (step3 (step2 (step1 (step0 (entry s V))))))) := by
  fail_if_success have h := (Held.enter 48 32 room now (t := entry s V) 29 30 _ rfl rfl (by decide) (by decide) (by decide) rfl rfl (fun _ => rfl : ∀ z, step0 z = _) rfl).2
  fail_if_success have h := (Held.enter 32 48 room now (t := entry s V) 30 29 _ rfl rfl (by decide) (by decide) (by decide) rfl rfl (fun _ => rfl : ∀ z, step0 z = _) rfl).2
  have h := (Held.enter 32 48 room now (t := entry s V) 29 30 _ rfl rfl (by decide) (by decide) (by decide) rfl rfl (fun _ => rfl : ∀ z, step0 z = _) rfl).2
  have h := h.write 29 _ (fun _ => rfl : ∀ z, step1 z = _) rfl
  fail_if_success have h := (h.str room 19 24 _ (by decide) (by decide) rfl rfl (fun _ => rfl : ∀ z, step2 z = _) rfl).2
  fail_if_success have h := (h.str room 20 16 _ (by decide) (by decide) rfl rfl (fun _ => rfl : ∀ z, step2 z = _) rfl).2
  have h := (h.str room 19 16 _ (by decide) (by decide) rfl rfl (fun _ => rfl : ∀ z, step2 z = _) rfl).2
  have h := h.write 19 _ (fun _ => rfl : ∀ z, step3 z = _) rfl
  -- as behind a call: `Held` again from its parts
  have h := Held.again 32 48 [(19, 16), (29, 0), (30, 8)] [19, 29] h.bottom (h.but _ rfl) h.saves h.now rfl rfl
  fail_if_success have h := (h.ldr room 19 8 _ (by decide) (by decide) rfl (fun _ => rfl : ∀ z, step4 s z = _) rfl).2
  have h := (h.ldr room 19 16 _ (by decide) (by decide) rfl (fun _ => rfl : ∀ z, step4 s z = _) rfl).2
  fail_if_success exact (h.leave (al := 8) room 30 29 _ (by decide) (by decide) (by decide) (by decide) rfl (fun _ => rfl : ∀ z, step5 s z = _) rfl).2.1.back rfl
  exact (h.leave (al := 8) room 29 30 _ (by decide) (by decide) (by decide) (by decide) rfl (fun _ => rfl : ∀ z, step5 s z = _) rfl).2.1.back rfl

/-- A called function changed x18. A claim with `free18 := true` can be proved; without it the same way is refused. -/
theorem free (room : StackGiven (48 + 32) E s) {t : StateSnap} (h : Held s 32 48 T os [(29, 0), (30, 8)] [18, 29, 30] t) : KeptAbi true 18 s (step5 s t).g := by
  have l := (h.leave (al := 8) room 29 30 _ (by decide) (by decide) (by decide) (by decide) rfl (fun _ => rfl : ∀ z, step5 s z = _) rfl).2.1
  fail_if_success have b := l.back rfl
  exact l.free18 rfl

/-- xzr as a target changes no register. -/
theorem zero_register (ds : List Nat) : mark 31 ds = ds := by rfl

/-- Refused: a place that meets a saved register. -/
theorem Wrong.place_taken : Free [(29, 0), (30, 8)] 8 8 = false := by rfl
/-- Refused: a register is saved after it was written. -/
theorem Wrong.saved_too_late : ¬ Source (mark 19 []) 19 := by decide
/-- Refused: a place that holds another register. -/
theorem Wrong.other_register : ((20, 16) : Nat × Nat) ∉ ([(19, 16), (29, 0), (30, 8)] : Layout) := by decide
/-- Refused: the return without x19 loaded again. -/
theorem Wrong.not_loaded : clear 30 (clear 29 [19, 29]) ≠ [] := by decide
/-- Refused, also for a claim with `free18 := true`: x19 is not loaded again. -/
theorem Wrong.not_only_18 : (clear 30 (clear 29 [18, 19, 29])).all (· == 18) = false := by rfl
end CertiFFI.Card.Tests.SavedRegisters
