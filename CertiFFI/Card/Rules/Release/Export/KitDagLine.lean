/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit

/-!
# `Release.Export.KitDagLine`: forward-branch (DAG) bodies (card-kit lane L2, K3)

Doug D1999. `SvebCardKit`'s line machinery (`stepSafe_line`, `line_entryToReturn`) asks each step
from index `k` to land at `k + 1`. A card body with forward branches (`b`, `b.cond`, `cbz`, all
to later instructions) instead lands at SOME later index `j > k` or at the return address. The
invariant `LineI`, the region `InLine` and the rank `lineRank` (instructions left from the current
index) are unchanged: a forward step lowers the rank because `j > k`. Backward branches (loops) are
not covered: they need a state measure, not an index rank.

* `stepSafe_dag`, `dag_entryToReturn`: `stepSafe_line` / `line_entryToReturn` with the forward
  premise `hstep` (from index `k`: some `j` with `k < j < n`, or `ret` with `Fin`).
* `pc_fall`, `pc_fwd`: the PC arithmetic a card's step uses: `base + 4k + 4 = base + 4(k + 1)` and
  `base + 4k + 4d = base + 4(k + d)` (a branch offset `SignExtend(imm:00) = 4d`).
-/

@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- **Forward-branch step safety.** Each body step from index `k` reaches a later index `j`
(`k < j < n`) with `Inv j`, or `ret` with `Fin`; `ret` is outside the body. -/
theorem stepSafe_dag (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (hn : 4 * n < 2 ^ 64)
    (hout : ¬ InLine base n ret)
    (hstep : ∀ k s t, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t →
        (∃ j, k < j ∧ j < n ∧ t.regs._PC = base + BitVec.ofNat 64 (4 * j) ∧ Inv j t) ∨
          (t.regs._PC = ret ∧ Fin t)) :
    StepSafeG step (LineI base n ret Inv Fin) (InLine base n) (lineRank base n) ret := by
  intro pc s t hin hpc hI hst
  rcases hI with ⟨k, hk, hpck, hinv⟩ | ⟨hr, _⟩
  · subst hpck
    rcases hstep k s t hk hpc hinv hst with ⟨j, hkj, hj, htp, hti⟩ | ⟨htp, htf⟩
    · refine ⟨Or.inl ⟨j, hj, htp, hti⟩, Or.inr ⟨⟨j, hj, htp⟩, ?_⟩⟩
      simp only [lineRank, htp, idx_of hn hj, idx_of hn hk]
      omega
    · exact ⟨Or.inr ⟨htp, htf⟩, Or.inl htp⟩
  · exact absurd (hr ▸ hin) hout

/-- **Forward-branch entry to return.** From index 0 with `Inv 0` and the oracle `Q`, a run
reaches `ret` with `Fin` and `Q`. -/
theorem dag_entryToReturn (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hn : 4 * n < 2 ^ 64) (hn0 : 0 < n) (hout : ¬ InLine base n ret)
    (hstep : ∀ k s t, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t →
        (∃ j, k < j ∧ j < n ∧ t.regs._PC = base + BitVec.ofNat 64 (4 * j) ∧ Inv j t) ∨
          (t.regs._PC = ret ∧ Fin t))
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : OracleKeptG step Q)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∃ m t, RunG step m s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  have hs : InLine base n s.regs._PC := ⟨0, hn0, by simp [hpc]⟩
  have hI : LineI base n ret Inv Fin s.regs._PC s := Or.inl ⟨0, hn0, by simp [hpc], h0⟩
  obtain ⟨m, t, hrun, hret, hIt, hqt⟩ := entryToReturnG step _ (InLine base n) (lineRank base n)
    ret s (stepSplitG step _ _ _ ret Q
      (stepSafe_dag step base ret n Inv Fin hn hout hstep) hprog hkeep) hs ⟨hI, hq⟩
  refine ⟨m, t, hrun, hret, ?_, hqt⟩
  rcases hIt with ⟨k, hk, hpk, _⟩ | ⟨_, hf⟩
  · exact absurd ⟨k, hk, hret ▸ hpk⟩ hout
  · exact hf

/-- Fall-through: the next instruction of index `k` is index `k + 1`. -/
theorem pc_fall (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Forward branch: an offset of `4 d` from index `k` is index `k + d`. -/
theorem pc_fwd (base : BitVec 64) (k d : Nat) :
    base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * d) =
      base + BitVec.ofNat 64 (4 * (k + d)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end CertiFFI.Card.Rules.Release.Export.SvebM1b
