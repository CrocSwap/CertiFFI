/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Main
/-!
# `Release.TwoRun.CalleeSummary.Push.Frame`: push's ABI, system and memory frames (D2309 C1)

From `Inv e s 0 s` at the call entry `s` and `Inv e s 19 t` at the return:

* `abiFrame`: `x19`–`x30` and `SP_EL0` as at entry (`g19_hi`, `spAt 19 = sp`), EL0 (`Inv.sys` at
  `PSTATE.EL`, a rebuild location).
* `sysFrame`: `Inv.sys`.
* `memFrame`: every low EL0 byte outside `foot e` (the four store ranges, `Ent.stores`) reads as at
  entry (`viewAt_out`: no trace write touches it).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- The bytes push writes: the frame record `[sp - 32, sp - 8)`, the pushed byte and the size. -/
def foot (x : BitVec 64) : Prop :=
  KitMem.InFootX (e.sp - 32#64) 16 x ∨ KitMem.InFootX (e.sp - 16#64) 8 x ∨
    KitMem.InFootX (e.a + e.n + 24#64) 1 x ∨ KitMem.InFootX (e.a + 8#64) 8 x

theorem wr_out {W : BitVec 64 → Option (BitVec 8)} {va x : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} (hn : n ≤ 2 ^ 64) (h : ¬ KitMem.InFootX va n x) : wr W va n f x = W x := by
  unfold wr
  rw [if_neg (fun hh => h ((lt_iff_inFoot hn).1 hh))]

theorem stepV_out (k : Nat) (W : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : ¬ e.foot x) : e.stepV k W x = W x := by
  unfold stepV
  split
  · exact wr_out (by decide) (fun hh => h (Or.inl hh))
  · exact wr_out (by decide) (fun hh => h (Or.inr (Or.inl hh)))
  · exact wr_out (by decide) (fun hh => h (Or.inr (Or.inr (Or.inl hh))))
  · exact wr_out (by decide) (fun hh => h (Or.inr (Or.inr (Or.inr hh))))
  · rfl

/-- **No trace write touches a byte outside `foot`.** -/
theorem viewAt_out (k : Nat) {x : BitVec 64} (h : ¬ e.foot x) : e.viewAt k x = e.V x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (e.stepV_out k _ h).trans ih

end Ent

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **The memory frame**, modulo the TBI tag (D2473: from `Inv.fr`). -/
theorem memFrame {e : Ent} {s t : State} (_h0 : Inv e s 0 s) (h19 : Inv e s 19 t) :
    KitMem.OwnWritesView s t (KitMem.TagClosed e.foot) := by
  intro x hx hf
  rw [← SeeResetView.el0ReadByte?_seeReset t, ← SeeResetView.el0ReadByte?_seeReset s]
  refine h19.fr x hx (fun r hr hin => hf ?_)
  obtain ⟨j, hj, htag⟩ := hin
  refine ⟨r.1 + BitVec.ofNat 64 j, ?_, htag⟩
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨j, hj, rfl⟩
  · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))

/-- **The system frame.** -/
theorem sysFrame {e : Ent} {s t : State} (h19 : Inv e s 19 t) : SysFrame s t := h19.sys

/-- **The ABI frame.** -/
theorem abiFrame {e : Ent} {s t : State} (h0 : Inv e s 0 s) (h19 : Inv e s 19 t)
    (hel : s.regs.PSTATE.EL = 0#2) : AbiFrame s t := by
  refine ⟨fun i hi h19i => ?_, ?_, ?_⟩
  · rw [h19.gpr, h0.gpr, e.g19_hi i h19i hi]
    rfl
  · rw [h19.sp, h0.sp]
    simp [Ent.spAt]
  · have h := congrArg (fun q : Regs => q.PSTATE.EL)
      (h19.sys (Loc.pstate .EL) (by simp [sysLocs, S3RebuildCfg.rebuildLocs, S3RebuildCfg.rLocs]))
    simp only [Loc.copy] at h
    exact h.symm.trans hel

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
