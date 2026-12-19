/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryEnv
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Splice
public import CertiFFI.Programs.Signer.Function.Deploy.Contract

/-! Guarded deployment windows on the suffix of a single spliced view. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {s0 : State} {k0 kS : LinuxK}
  {seq : List RunStep} {ys : List State} {kp ks vs : List LinuxK} {x : RealRun}
  {cyc : List RunStep → Nat → RunStep → Prop}

/-- The raw guard quantifies over all good decompositions of the projected
step, including ones other than the recorded decomposition. -/
theorem guarded_windows
    (hp : PrefixView (linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys kp)
    (hk : kp.getLast? = some kS)
    (hl : ys.length + (threadStates seq main).length = (x.states main).length)
    (hv : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs)
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks) :
    ∃ ws, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        (linuxOS vvar vdso fa) real D tidOf main x k0 (ys ++ threadStates seq main) ws ∧
      ∀ (W : WinSpec) (i0 : Nat) (e : State),
        let u := userSide e
        let guard := fun i => ∀ j a b k l, i0 ≤ j → j < i →
          sufPrev main s0 seq j = some a → (threadStates seq main)[j]? = some b →
          SegStart main seq ks j k → SegStart main seq ks (j+1) l →
          ¬ StepSyncP (linuxOS vvar vdso fa) real D (tidOf main)
            (PredW (linuxOS vvar vdso fa) W u) k a l b
        let mem := fun i s => guard i → SysCfgM s ∧ RangeOK (W.Rd u) (W.Rx u) (W.Rw u) s
        (∀ k, SegStart main seq ks i0 k →
          LinuxQuiet (tidOf main) (W.F u) k u ∧ RseqCsIsolated (tidOf main) k) →
        (∀ i s, InWindowS main s0 seq i0 (W.ret u) i → sufPrev main s0 seq i = some s →
          s.regs.PSTATE.EL = 0#2 → SysCfgR s ∧ mem i s) →
        (∀ i k a l p, i0 ≤ i → InWindowS main s0 seq i0 (W.ret u) (i+1) →
          SegEnds main s0 seq ks i k a l p → p.regs.PSTATE.EL = 0#2 →
          SysCfgR p ∧ mem i p ∧ (∀ va, W.F u va → ¬ k.lazyFree va) ∧
          (∀ r, k.rseqReg (tidOf main) = some r → ∀ va, W.F u va →
            ¬ InBuffersT (linuxRseq r.1).kernelFields va) ∧
          (∀ va, W.F u va → ∀ w, VvarByte k w → ¬ TagAlias w va)) →
        WindowBody vvar vdso fa real D tidOf main W x (ys ++ threadStates seq main) ws
          (ys.length + i0) e := by
  obtain ⟨ws, view, start, step⟩ := splice_at_seal hp hk hl hv
  refine ⟨ws, view, ?_⟩
  intro W i0 e u guard mem quiet current action
  have hj := hp.2.2.2.2.2
  have record (j k) (h : SegStart main seq ks j k) : ws[ys.length + j]? = some k := by
    have pos := (List.getElem?_eq_some_iff.mp (segStart_record hv h)).choose
    rw [hv.2.2.1] at pos
    have len := view.2.2.1
    rw [List.length_append] at len
    have lt : ys.length + j < ws.length := by omega
    have hw : ws[ys.length + j]? = some ws[ys.length + j] :=
      List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
    exact hw.trans (congrArg some (segStart_unique (start _ _ hw) h))
  have shift (i) (nc : NoCallSince (linuxOS vvar vdso fa) real D (tidOf main)
      (PredW (linuxOS vvar vdso fa) W u) x main (ys ++ threadStates seq main) ws
        (ys.length + i0) (ys.length + i)) : guard i := by
    intro j a b k l lo hi ha hb h k'
    refine nc (ys.length + j) a b k l (by omega) (by omega)
      ((prev_suf hj j).trans ha) ?_ (record _ _ h) ?_
    · rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    · rw [Nat.add_assoc]; exact record _ _ k'
  refine ⟨fun k h => quiet k (start _ _ h), ?_, ?_⟩
  · intro m s win hs el
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show ys.length ≤ m by have := win.1; omega)
    rw [prev_suf hj] at hs
    obtain ⟨r, h⟩ := current i s (window_suf hj win) hs el
    exact ⟨r, fun nc => h (shift i nc)⟩
  · intro m a b k l lo win ha hb hk hl
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show ys.length ≤ m by omega)
    rw [Nat.add_assoc] at win
    obtain ⟨kp, p, chain, ends, arm⟩ := step i a b k l ha hb hk hl
    refine ⟨kp, p, chain, ?_, arm⟩
    intro el
    obtain ⟨r, h, lazy, area, sep⟩ :=
      action i k a kp p (by omega) (window_suf hj win) ends el
    exact ⟨r, fun nc => h (shift i nc), segEnds_viewKept run ends lazy area sep⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
