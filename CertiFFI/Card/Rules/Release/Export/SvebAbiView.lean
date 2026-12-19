/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.AbiProjection
public import IsaWitness.UserView.Interface.Abi
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Translate.View
/-!
# IsaWitness.Release.Export.SvebAbiView

A0 (D1743, additive): the ABI view of a state, `abiView : State → UserView.Abi.View`. Generic: no
program names.

* Registers come from the one EL0 user projection `projRegs` (PC, SP_EL0, X0-X30, V0-V31 low 128,
  FPCR; its completeness over the EL0-visible locations is P5-1's `projLocs` result), plus
  PSTATE.DIT and PSTATE.SSBS. `pc` is `_PC` at EL0 (`abiView_pc`); at EL ≠ 0 it is ELR.
* `mem` is `projMem`, i.e. `el0ReadByte?`: the byte an EL0 data read returns, `none` on a fault.
* `readable va`: an EL0 data read of `va` translates (`el0ReadPA?`). `exec va`: an EL0 fetch of
  `va` translates (`el0FetchPA?`, the model's own fetch walk). Both are translation-only: with
  hardware AF updates off, a page whose leaf has AF = 0 is not readable here (Linux maps it and
  sets AF on the first fault), so ABI claims assume AF = 1 or hardware AF for their pages; and a
  Device page translates (readable) while its `mem` is `none`, so the Abi `Readable` (which also
  asks `mem` isSome) is the stronger of the two.
* `read64`/`readLE` are little-endian by definition: binding them to a load's value needs EL0 data
  little-endian, through the model's own BigEndian query (the regime's E0E), not SCTLR_EL1.E0E.

Lemmas: the projections; `abiView_congr` (equal `projRegs`, DIT, SSBS and EL0 views give equal
views); `read64_of_bytes` (bytes in the view give `read64`).
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebAbiView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

theorem abiView_pc (s : State) (h : s.regs.PSTATE.EL = 0#2) : (abiView s).pc = s.regs._PC := by
  simp [abiView, projRegs, h]

theorem abiView_gpr (s : State) (i : Fin 31) : (abiView s).gpr i = s.regs.gpr[i] := rfl

theorem abiView_sp (s : State) : (abiView s).sp = s.regs.SP_EL0 := rfl

theorem abiView_mem (s : State) (va : BitVec 64) : (abiView s).mem va = el0ReadByte? s va := rfl

theorem abiView_exec (s : State) (va : BitVec 64) :
    (abiView s).exec va = (el0FetchPA? s va).isSome := rfl

theorem abiView_readable (s : State) (va : BitVec 64) :
    (abiView s).readable va = (el0ReadPA? s va).isSome := rfl

/-- The view depends only on the user registers, DIT, SSBS and the EL0 read/fetch views. -/
theorem abiView_congr {s t : State} (hr : projRegs t = projRegs s)
    (hd : t.regs.PSTATE.DIT = s.regs.PSTATE.DIT) (hs : t.regs.PSTATE.SSBS = s.regs.PSTATE.SSBS)
    (hm : ∀ va, el0ReadByte? t va = el0ReadByte? s va)
    (hrd : ∀ va, el0ReadPA? t va = el0ReadPA? s va)
    (hex : ∀ va, el0FetchPA? t va = el0FetchPA? s va) : abiView t = abiView s := by
  simp only [abiView, hr, hd, hs]
  congr 1
  · funext va; exact hm va
  · funext va; rw [hrd va]
  · funext va; rw [hex va]

/-- If the `n` bytes at `p` are the bytes of `w` from bit `off`, `readLE` reads `w`'s window. -/
theorem readLE_of_bytes {N : Nat} (w : BitVec N) (v : View) :
    ∀ (n off : Nat) (p : VA), (∀ i < n, v.mem (addr p i) = some (w.extractLsb' (off + 8 * i) 8)) →
      readLE v p n = some (w.extractLsb' off (8 * n)).toNat := by
  intro n
  induction n with
  | zero => intro off p _; simp [readLE]
  | succ n ih =>
    intro off p h
    have h0 := h 0 (by omega)
    have hr := ih (off + 8) (addr p 1) (fun i hi => by
      have := h (i + 1) (by omega)
      have ha : addr (addr p 1) i = addr p (i + 1) := by
        simp only [addr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [ha, this]; congr 2; omega)
    have hp : addr p 0 = p := by simp [addr]
    rw [hp] at h0
    simp only [readLE, h0, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_zero, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_succ, Nat.add_comm (8 * n) 8,
      Nat.pow_add, Nat.mod_mul]

/-- Eight bytes of `w` from bit `off` at `p` give `read64 v p`. -/
theorem read64_of_bytes {N : Nat} (w : BitVec N) (v : View) (off : Nat) (p : VA)
    (h : ∀ i < 8, v.mem (addr p i) = some (w.extractLsb' (off + 8 * i) 8)) :
    read64 v p = some (w.extractLsb' off 64) := by
  simp only [read64, readLE_of_bytes w v 8 off p h, Option.map_some, Option.some.injEq]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end CertiFFI.Card.Rules.Release.Export.SvebAbiView
