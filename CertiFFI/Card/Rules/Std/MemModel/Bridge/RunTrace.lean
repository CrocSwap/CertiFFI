/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecEnd
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRead
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunObservation
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.Trace
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
public section
/-!
# Option B (B1): Sail-format run carrier, linearized log, and prefix/offset lemmas

Defines the Sail-format run carrier `RunTrace` (sequence of `RunStep.cycle` hardware cycles and
`RunStep.atomic` external OS/environment byte-write blocks), its linearized Sail event log
`runLog`, its sequential prefix memory `memAt`, and its linearized single-thread `HwTrace` proof
device `asTrace` (`docs/memmodel/O-LINUX-B.md`, B1).

`asTrace R` is a proof device ONLY — C2 (`ConformsRunV2`) is NOT stated over `asTrace R`; B3–B5
will construct the linearized execution from a multi-agent realizing execution +
`BlocksAtBoundaries` and restrict `obs_eq_replay` back to each cycle `i`.

Key lemmas:
* `atomicEvent_covered`, `atomicEvent_inRange`, `atomicLog_covered`, `atomicLog_inRange`.
* `memFn_replayWrites_atomicLog`: replaying `atomicLog ws` agrees with functional byte-write
  application (`applyWritesFn`, identical to `Conformance.applyWrites`).
* `bytesOfLog_length_indep`: `(bytesOfLog cls log m acc inst).length` is independent of `m`,
  `acc`, and `inst`, giving exact `List.flatMap` length accounting for `runLog` and `runObs`.
* `runLog_take_succ`, `memAt_zero`, `memAt_succ`, `runBs_take_succ`, `runObs_cycle_eq`.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

theorem atomicEvent_covered (w : Addr × BitVec 8) : Covered armCls (atomicEvent w) := rfl

theorem atomicEvent_inRange (w : Addr × BitVec 8) : InRange (atomicEvent w) :=
  Nat.succ_le_of_lt w.1.isLt

theorem atomicLog_covered (ws : List (Addr × BitVec 8)) :
    ∀ e ∈ atomicLog ws, Covered armCls e := by
  intro e he
  rcases List.mem_map.1 he with ⟨w, _, rfl⟩
  exact atomicEvent_covered w

theorem atomicLog_inRange (ws : List (Addr × BitVec 8)) :
    ∀ e ∈ atomicLog ws, InRange e := by
  intro e he
  rcases List.mem_map.1 he with ⟨w, _, rfl⟩
  exact atomicEvent_inRange w

theorem runLog_covered (R : RunTrace)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e) :
    ∀ e ∈ runLog R, Covered armCls e := by
  intro e he
  rcases List.mem_flatMap.1 he with ⟨st, hst, hes⟩
  cases st with
  | cycle x => exact hcov x hst e hes
  | atomic _ ws => exact atomicLog_covered ws e hes

theorem runLog_inRange (R : RunTrace)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e) :
    ∀ e ∈ runLog R, InRange e := by
  intro e he
  rcases List.mem_flatMap.1 he with ⟨st, hst, hes⟩
  cases st with
  | cycle x => exact hrange x hst e hes
  | atomic _ ws => exact atomicLog_inRange ws e hes

theorem applyEvent_atomicEvent (m : Std.ExtHashMap Nat (BitVec 8)) (w : Addr × BitVec 8) :
    applyEvent m (atomicEvent w) = m.insert w.1.toNat w.2 := by
  simp [applyEvent, atomicEvent, writeList]

theorem memFn_insert_addr (m : Std.ExtHashMap Nat (BitVec 8)) (w : Addr × BitVec 8) :
    memFn (m.insert w.1.toNat w.2) = fun a => if a = w.1 then w.2 else memFn m a := by
  funext a
  unfold memFn
  by_cases h : a = w.1
  · subst h; simp
  · have hne : w.1.toNat ≠ a.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq.symm)
    simp [Std.ExtHashMap.getD_insert, h, hne]

/-- Replaying `atomicLog ws` agrees with functional byte-write application `applyWritesFn`. -/
theorem memFn_replayWrites_atomicLog : ∀ (ws : List (Addr × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)),
    memFn (replayWrites (atomicLog ws) m) = applyWritesFn (memFn m) ws
  | [], _ => rfl
  | w :: ws, m => by
    have hcons : atomicLog (w :: ws) = atomicEvent w :: atomicLog ws := rfl
    rw [hcons]
    simp only [replayWrites, List.foldl_cons, applyWritesFn]
    rw [applyEvent_atomicEvent]
    have ih := memFn_replayWrites_atomicLog ws (m.insert w.1.toNat w.2)
    simp only [replayWrites, applyWritesFn] at ih
    rw [ih, memFn_insert_addr]

/-- `(bytesOfLog cls log m acc inst).length` does not depend on `m`, `acc`, or `inst`. -/
theorem bytesOfLog_length_indep (cls : AccCls) :
    ∀ (log : List Sail.ConcurrencyInterfaceV1.Event)
      (m1 m2 : Std.ExtHashMap Nat (BitVec 8)) (acc1 acc2 inst1 inst2 : Nat),
      (bytesOfLog cls log m1 acc1 inst1).length = (bytesOfLog cls log m2 acc2 inst2).length
  | [], _, _, _, _, _, _ => rfl
  | e :: es, m1, m2, acc1, acc2, inst1, inst2 => by
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u =>
        exact bytesOfLog_length_indep cls es m1 m2 acc1 acc2 (inst1 + 1) (inst2 + 1)
      | _ =>
        simp only [bytesOfLog]
        split
        · simp only [List.length_append, bytesOfAccess, List.length_map, readList,
            List.length_range]
          congr 1
          exact bytesOfLog_length_indep cls es m1 m2 (acc1 + 1) (acc2 + 1) inst1 inst2
        · exact bytesOfLog_length_indep cls es m1 m2 acc1 acc2 inst1 inst2
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact bytesOfLog_length_indep cls es m1 m2 acc1 acc2 inst1 inst2
      | some v =>
        simp only [bytesOfLog]
        split
        · simp only [List.length_append, bytesOfAccess, List.length_map, writeList,
            List.length_ofFn]
          congr 1
          exact bytesOfLog_length_indep cls es (applyEvent m1 _) (applyEvent m2 _)
            (acc1 + 1) (acc2 + 1) inst1 inst2
        · exact bytesOfLog_length_indep cls es (applyEvent m1 _) (applyEvent m2 _)
            acc1 acc2 inst1 inst2
    | _ => exact bytesOfLog_length_indep cls es m1 m2 acc1 acc2 inst1 inst2

theorem bytesOfLog_atomicLog_length :
    ∀ (ws : List (Addr × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst : Nat),
      (bytesOfLog armCls (atomicLog ws) m acc inst).length = ws.length
  | [], _, _, _ => rfl
  | w :: ws, m, acc, inst => by
    have hcons : atomicLog (w :: ws) = atomicEvent w :: atomicLog ws := rfl
    rw [hcons]
    simp only [atomicEvent, bytesOfLog, armCls, List.length_append, bytesOfAccess,
      List.length_map, writeList, List.length_ofFn, List.length_cons]
    rw [bytesOfLog_atomicLog_length ws _ (acc + 1) inst]
    omega

theorem bytesOfLog_stepLog_length (st : RunStep) (m : Std.ExtHashMap Nat (BitVec 8))
    (acc inst : Nat) :
    (bytesOfLog armCls (stepLog st) m acc inst).length = (stepObsList st).length := by
  cases st with
  | cycle x =>
    simp only [stepLog, stepObsList, List.length_ofFn]
    exact bytesOfLog_length_indep armCls x.log m x.mem acc 0 inst 0
  | atomic _ ws =>
    simp only [stepLog, stepObsList, List.length_map]
    exact bytesOfLog_atomicLog_length ws m acc inst

theorem runObsList_length_aux :
    ∀ (ss : List RunStep) (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst : Nat),
      (bytesOfLog armCls (ss.flatMap stepLog) m acc inst).length =
        (ss.flatMap stepObsList).length
  | [], _, _, _ => rfl
  | st :: ss, m, acc, inst => by
    simp only [List.flatMap_cons]
    obtain ⟨acc', inst', happ⟩ := bytesOfLog_append armCls (stepLog st) (ss.flatMap stepLog)
      m acc inst
    rw [happ, List.length_append, List.length_append, bytesOfLog_stepLog_length,
      runObsList_length_aux ss _ acc' inst']

theorem runObsList_length (R : RunTrace) :
    (bytesOfLog armCls (runLog R) R.init 0 0).length = (runObsList R).length :=
  runObsList_length_aux R.steps R.init 0 0

/-- Every valid access has a recorded byte, so the default in runObs is unreachable. -/
theorem runObs_eq_get (R : RunTrace) (i : Fin (runBs R).length) :
    runObs R i = (runObsList R)[i.val]'(by rw [← runObsList_length R]; exact i.isLt) := by
  have h : i.val < (runObsList R).length := by rw [← runObsList_length R]; exact i.isLt
  unfold runObs
  rw [List.getElem?_eq_getElem h]
  rfl

theorem runLog_append (m : Std.ExtHashMap Nat (BitVec 8)) (a b : List RunStep) :
    runLog ⟨m, a ++ b⟩ = runLog ⟨m, a⟩ ++ runLog ⟨m, b⟩ := by
  simp [runLog, List.flatMap_append]

theorem runLog_take_succ (R : RunTrace) (i : Nat) (st : RunStep)
    (h : R.steps[i]? = some st) :
    runLog ⟨R.init, R.steps.take (i + 1)⟩ = runLog ⟨R.init, R.steps.take i⟩ ++ stepLog st := by
  simp [runLog, List.take_add_one, h, List.flatMap_append]

theorem memAt_zero (R : RunTrace) : memAt R 0 = R.init := rfl

theorem memAt_succ (R : RunTrace) (i : Nat) (st : RunStep) (h : R.steps[i]? = some st) :
    memAt R (i + 1) = replayWrites (stepLog st) (memAt R i) := by
  simp only [memAt, runLog_take_succ R i st h, replayWrites_append]

theorem stepOffset_eq_obsLen (R : RunTrace) (i : Nat) :
    stepOffset R i = ((R.steps.take i).flatMap stepObsList).length :=
  runObsList_length_aux (R.steps.take i) R.init 0 0

theorem runBs_take_succ (R : RunTrace) (i : Nat) (st : RunStep) (h : R.steps[i]? = some st) :
    ∃ acc' inst',
      bytesOfLog armCls (runLog ⟨R.init, R.steps.take (i + 1)⟩) R.init 0 0 =
        bytesOfLog armCls (runLog ⟨R.init, R.steps.take i⟩) R.init 0 0 ++
          bytesOfLog armCls (stepLog st) (memAt R i) acc' inst' := by
  rw [runLog_take_succ R i st h]
  exact bytesOfLog_append armCls _ _ R.init 0 0

theorem runObs_cycle_eq (R : RunTrace) (i : Nat) (x : HwTrace) (h : R.steps[i]? = some (.cycle x))
    (k : Fin x.bs.length) :
    ∃ hk : stepOffset R i + k.val < (runBs R).length,
      runObs R ⟨stepOffset R i + k.val, hk⟩ = x.obs k := by
  have hi : i < R.steps.length := Nat.lt_of_not_ge fun hge => by
    simp [List.getElem?_eq_none hge] at h
  have hsplit : R.steps = R.steps.take i ++ [IsaWitness.Std.MemModel.Bridge.RunStep.cycle x] ++ R.steps.drop (i + 1) := by
    calc R.steps
      _ = R.steps.take i ++ R.steps.drop i := (List.take_append_drop i R.steps).symm
      _ = R.steps.take i ++ (IsaWitness.Std.MemModel.Bridge.RunStep.cycle x :: R.steps.drop (i + 1)) := by
        rw [List.drop_eq_getElem_cons hi]
        have hg : R.steps[i] = IsaWitness.Std.MemModel.Bridge.RunStep.cycle x := by
          simpa [List.getElem?_eq_getElem hi] using h
        rw [hg]
      _ = R.steps.take i ++ [IsaWitness.Std.MemModel.Bridge.RunStep.cycle x] ++ R.steps.drop (i + 1) := by
        simp [List.append_assoc]
  have hobs : runObsList R =
      (R.steps.take i).flatMap stepObsList ++ List.ofFn x.obs ++
        (R.steps.drop (i + 1)).flatMap stepObsList := by
    calc runObsList R
      _ = (R.steps.take i ++ [IsaWitness.Std.MemModel.Bridge.RunStep.cycle x] ++ R.steps.drop (i + 1)).flatMap stepObsList :=
        congrArg (List.flatMap stepObsList) hsplit
      _ = _ := by simp [List.flatMap_append, stepObsList]
  have hk_isLt : k.val < (bytesOfLog armCls x.log x.mem 0 0).length := k.isLt
  have hk_lt : stepOffset R i + k.val < (runBs R).length := by
    rw [runObsList_length R, hobs, stepOffset_eq_obsLen R i]
    simp only [List.length_append, List.length_ofFn]
    omega
  refine ⟨hk_lt, ?_⟩
  rw [runObs_eq_get]
  simp only [hobs, stepOffset_eq_obsLen R i]
  have h1 : ((R.steps.take i).flatMap stepObsList).length + k.val <
      ((R.steps.take i).flatMap stepObsList ++ List.ofFn x.obs).length := by
    simp only [List.length_append, List.length_ofFn]; omega
  rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, List.getElem_ofFn]

end CertiFFI.Card.Rules.Std.MemModel.Bridge
