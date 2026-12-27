/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.ObsChainMT
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMTX
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
public section
/-!
# Lane CO: structure of N-thread realisations

* `poMT_imp`, `poMT_of`: on a bridge run, N-thread `po` holds exactly between step events of the
  same agent in increasing linear (byte) order.
* `mtxLift`: an `RealizesRunMTX` execution with its run-level exclusive pairs removed from
  `rmw`/`lxsx` is an `RealizesRunMT` execution (`mtxLift_realizes`).

Consumers (`MultiPEExec`, DRF-SC, run-level exclusives) are in
`IsaWitness.Release.Export.MemModelConcurrency`, which may import both the bridge and the
cat-level exports.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

theorem localLt_of_stepPo_aux_MT (st : RunStep) (y1 y2 : st.toIface.evType)
    (h : Conformance.stepPo st.toIface y1 y2) :
    (localIdxOf st y1).val < (localIdxOf st y2).val := by
  cases st with
  | atomic _ _ => exact h
  | cycle c =>
    rcases y1 with ⟨a1, h1⟩; rcases y2 with ⟨a2, h2⟩
    cases a1 with
    | inr _ => simp [Bridge.toIface, toExec, evOf] at h1
    | inl k1 =>
      cases a2 with
      | inr _ => simp [Bridge.toIface, toExec, evOf] at h2
      | inl k2 =>
        obtain ⟨i, j, hi, hj, hlt⟩ := h
        injection hi with hi; injection hj with hj; subst hi hj; exact hlt

theorem localLt_of_stepPo_MT (R : RunTrace) (i : Fin R.toIface.steps.length)
    (e1 e2 : (R.toIface.steps[i]).evType) (h : Conformance.stepPo R.toIface.steps[i] e1 e2) :
    (runEvLocalIdx R i e1).val < (runEvLocalIdx R i e2).val := by
  have hstep := toIface_step_get R i
  have hcast : ∀ {s1 s2 : IsaWitness.Std.MemModel.Conformance.HwRunStep} (h : s1 = s2) (a b : s1.evType),
      Conformance.stepPo s1 a b ↔ Conformance.stepPo s2 (h ▸ a) (h ▸ b) := by
    intro s1 s2 h a b; cases h; exact Iff.rfl
  rw [hcast hstep e1 e2] at h
  exact localLt_of_stepPo_aux_MT _ _ _ h

section
variable {R : RunTrace} {thr : Nat → Nat}

theorem agentTid_step_isSome (i : Fin R.toIface.steps.length) (x : (R.toIface.steps[i]).evType) :
    (Conformance.RunEv.agentTid thr (.step i x)).isSome = true := by
  simp only [Conformance.RunEv.agentTid]
  split <;> rfl

/-- N-thread `po` relates step events of the same agent in increasing linear order. -/
theorem poMT_imp {a b : Conformance.RunEv R.toIface} (h : Conformance.runPoMT R.toIface thr a b) :
    ∃ j1 j2 : Fin (runBs R).length, fromRunEv R a = .inl j1 ∧ fromRunEv R b = .inl j2 ∧
      Conformance.RunEv.agentTid thr a = Conformance.RunEv.agentTid thr b ∧ j1.val < j2.val := by
  cases a with
  | init _ => cases b <;> simp [Conformance.runPoMT] at h
  | step i1 x1 =>
    cases b with
    | init _ => simp [Conformance.runPoMT] at h
    | step i2 x2 =>
      refine ⟨toLinIdx R i1 x1, toLinIdx R i2 x2, rfl, rfl, ?_⟩
      by_cases hi : i1 = i2
      · subst hi
        simp only [Conformance.runPoMT, ↓reduceDIte] at h
        exact ⟨rfl, (toLinIdx_lt_iff R i1 i1 x1 x2).2
          (.inr ⟨rfl, localLt_of_stepPo_MT R i1 x1 x2 h⟩)⟩
      · simp only [Conformance.runPoMT, hi, ↓reduceDIte] at h
        have hcyc : ∃ c1 c2, R.toIface.steps[i1] = .cycle c1 ∧ R.toIface.steps[i2] = .cycle c2 ∧
            i1.val < i2.val ∧ thr i1.val = thr i2.val := by
          revert h
          cases R.toIface.steps[i1] <;> cases R.toIface.steps[i2] <;> simp
        obtain ⟨c1, c2, hs1, hs2, hlt, hthr⟩ := hcyc
        refine ⟨?_, (toLinIdx_lt_iff R i1 i2 x1 x2).2 (.inl hlt)⟩
        simp only [Conformance.RunEv.agentTid, hs1, hs2, hthr]

/-- Step events of the same agent in increasing linear order are N-thread `po`-related. -/
theorem poMT_of {a b : Conformance.RunEv R.toIface}
    (hag : Conformance.RunEv.agentTid thr a = Conformance.RunEv.agentTid thr b)
    {j1 j2 : Fin (runBs R).length} (ha : fromRunEv R a = .inl j1) (hb : fromRunEv R b = .inl j2)
    (hlt : j1.val < j2.val) : Conformance.runPoMT R.toIface thr a b := by
  cases a with
  | init _ => simp [fromRunEv] at ha
  | step i1 x1 =>
    cases b with
    | init _ => simp [fromRunEv] at hb
    | step i2 x2 =>
      simp only [fromRunEv, Sum.inl.injEq] at ha hb
      subst ha hb
      rcases (toLinIdx_lt_iff R i1 i2 x1 x2).1 hlt with histep | ⟨rfl, hloc⟩
      · have hne : i1 ≠ i2 := fun heq => by subst heq; omega
        simp only [Conformance.runPoMT, hne, ↓reduceDIte]
        simp only [Conformance.RunEv.agentTid] at hag
        revert hag
        cases R.toIface.steps[i1] <;> cases R.toIface.steps[i2] <;>
          simp only [Option.some.injEq] <;> omega
      · simp only [Conformance.runPoMT, ↓reduceDIte]
        exact stepPo_of_localLt_MT R i1 x1 x2 hloc

/-- An `RealizesRunMTX` execution with the run-level exclusive pairs removed. -/
@[expose] def mtxLift (R : RunTrace) (ex : CandidateExec (Conformance.RunEv R.toIface)) :
    CandidateExec (Conformance.RunEv R.toIface) :=
  { ex with rmw := Conformance.liftCycleRel R.toIface (fun tr => tr.base.rmw),
            lxsx := Conformance.liftCycleRel R.toIface (fun tr => tr.base.lxsx) }

theorem mtxLift_realizes {v : Variant} {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hX : Conformance.RealizesRunMTX v R.toIface thr ex) :
    Conformance.RealizesRunMT v R.toIface thr (mtxLift R ex) := by
  obtain ⟨hev, hpo, hrmw, hamo, hlxsx, hsm, hd, hcc, ho, hval, htot, hmin, hwf⟩ := hX
  refine ⟨hev, hpo, rfl, hamo, rfl, hsm, hd, hcc, ho, hval, htot, hmin, ?_⟩
  exact
    { rf_type := hwf.rf_type, rf_func := hwf.rf_func, co_loc := hwf.co_loc,
      co_irrefl := hwf.co_irrefl, co_trans := hwf.co_trans,
      co_total_same_loc := hwf.co_total_same_loc
      rmw_type := fun r w h => hwf.rmw_type r w (by rw [hrmw]; exact .inl h) }

end

end CertiFFI.Card.Rules.Std.MemModel.Bridge
