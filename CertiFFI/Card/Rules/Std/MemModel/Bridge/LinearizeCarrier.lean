/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.ExecIface
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecIface
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
public section
/-!
# Option B (B3): Linearization carrier bijection, metadata agreement, and `rf` transport

Connects a Sail-format run `R : Bridge.RunTrace` to its generic multi-agent run
`R.toIface : Conformance.HwRunTrace` and builds the exact carrier bijection between the linearized
single-thread carrier `BEv (runBs R)` and the multi-agent carrier `Conformance.RunEv R.toIface`:

* `RunTrace.toIface`: maps `Bridge.RunTrace` to `Conformance.HwRunTrace`.
* `bytesOfLog_meta_indep`: `isWrite`, `addr`, and (on writes) `val` of `bytesOfLog` are
  independent of the memory, access counter, and instruction counter.
* `fromRunEv` / `toRunEv`: mutual inverses between `Conformance.RunEv R.toIface` and
  `BEv (runBs R)`.
* `runBaseEv_agree`: exact agreement of `isW`, `isR`, `isExplicit`, `isTag`, `loc`, `size`,
  and `val` (using `runObs R` on reads) between `runBaseEv R.toIface e` and
  `evOfT (memFn R.init) (runObs R) (fromRunEv R e)`.
* `linSrc`, `linSrc_validSrc`, `linSrc_rf`: transports the existential `rf` of any
  `RealizesRunV2` execution `ex` to a `Thread.ValidSrc` for `asTrace R`.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-- Convert a bridge `RunAgent` to `Conformance.AtomicAgent`. -/
@[expose] def RunAgent.toIface : RunAgent → Conformance.AtomicAgent
  | .os => .os
  | .env => .env

/-- Convert a bridge `RunStep` to `Conformance.HwRunStep`. -/
@[expose] def RunStep.toIface : RunStep → Conformance.HwRunStep
  | .cycle x => .cycle (Bridge.toIface x)
  | .atomic who ws => .atomic who.toIface ws

/-- Convert a bridge `RunTrace` to `Conformance.HwRunTrace`. -/
@[expose] def RunTrace.toIface (R : RunTrace) : Conformance.HwRunTrace :=
  ⟨memFn R.init, R.steps.map RunStep.toIface⟩

/-! ## `bytesOfLog` metadata invariance -/

private inductive PairRel {α : Type} (P : α → α → Prop) : List α → List α → Prop where
  | nil : PairRel P [] []
  | cons {a b : α} {l1 l2 : List α} : P a b → PairRel P l1 l2 → PairRel P (a :: l1) (b :: l2)

private theorem PairRel.append {α : Type} {P : α → α → Prop} {a1 a2 b1 b2 : List α}
    (ha : PairRel P a1 a2) (hb : PairRel P b1 b2) : PairRel P (a1 ++ b1) (a2 ++ b2) := by
  induction ha with
  | nil => exact hb
  | cons hab _ ih => exact .cons hab ih

private theorem PairRel.getElem {α : Type} {P : α → α → Prop} :
    ∀ {l1 l2 : List α}, PairRel P l1 l2 →
      ∀ (j : Nat) (h1 : j < l1.length) (h2 : j < l2.length), P l1[j] l2[j]
  | [], [], .nil, j, h1, _ => (Nat.not_lt_zero j h1).elim
  | _ :: _, _ :: _, .cons hab _, 0, _, _ => hab
  | _ :: _, _ :: _, .cons _ htl, j + 1, h1, h2 =>
      PairRel.getElem htl j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private def BAccMetaEq (b1 b2 : BAcc) : Prop :=
  b1.isWrite = b2.isWrite ∧ b1.addr = b2.addr ∧ (b1.isWrite = true → b1.val = b2.val)

private theorem pairRel_bytesOfAccess (w : Bool) (l1 l2 : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc1 acc2 inst1 inst2 : Nat)
    (h : PairRel (fun p1 p2 => p1.1 = p2.1 ∧ (w = true → p1.2 = p2.2)) l1 l2) :
    PairRel BAccMetaEq (bytesOfAccess w l1 k acc1 inst1)
      (bytesOfAccess w l2 k acc2 inst2) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons ⟨rfl, congrArg (BitVec.ofNat 64) hab.1, fun hw => hab.2 hw⟩ ih

private theorem pairRel_readList (m1 m2 : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat) :
    PairRel (fun p1 p2 => p1.1 = p2.1 ∧ (false = true → p1.2 = p2.2))
      (readList m1 pa size) (readList m2 pa size) := by
  unfold readList
  induction (List.range size) with
  | nil => exact .nil
  | cons x xs ih => exact .cons ⟨rfl, fun h => by cases h⟩ ih

private theorem pairRel_writeList (pa size : Nat) (v : BitVec (8 * size)) :
    PairRel (fun p1 p2 => p1.1 = p2.1 ∧ (true = true → p1.2 = p2.2))
      (writeList pa size v) (writeList pa size v) := by
  induction (writeList pa size v) with
  | nil => exact .nil
  | cons x xs ih => exact .cons ⟨rfl, fun _ => rfl⟩ ih

private theorem pairRel_bytesOfLog (cls : AccCls) :
    ∀ (log : List Sail.ConcurrencyInterfaceV1.Event)
      (m1 m2 : Std.ExtHashMap Nat (BitVec 8)) (acc1 acc2 inst1 inst2 : Nat),
      PairRel BAccMetaEq (bytesOfLog cls log m1 acc1 inst1)
        (bytesOfLog cls log m2 acc2 inst2)
  | [], _, _, _, _, _, _ => .nil
  | e :: es, m1, m2, acc1, acc2, inst1, inst2 => by
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u => exact pairRel_bytesOfLog cls es m1 m2 acc1 acc2 (inst1 + 1) (inst2 + 1)
      | _ =>
        simp only [bytesOfLog]
        split
        · exact (pairRel_bytesOfAccess false _ _ _ acc1 acc2 inst1 inst2
            (pairRel_readList m1 m2 pa size)).append
            (pairRel_bytesOfLog cls es m1 m2 (acc1 + 1) (acc2 + 1) inst1 inst2)
        · exact pairRel_bytesOfLog cls es m1 m2 acc1 acc2 inst1 inst2
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact pairRel_bytesOfLog cls es m1 m2 acc1 acc2 inst1 inst2
      | some v =>
        simp only [bytesOfLog]
        split
        · exact (pairRel_bytesOfAccess true _ _ _ acc1 acc2 inst1 inst2
            (pairRel_writeList pa size v)).append
            (pairRel_bytesOfLog cls es (applyEvent m1 _) (applyEvent m2 _)
              (acc1 + 1) (acc2 + 1) inst1 inst2)
        · exact pairRel_bytesOfLog cls es (applyEvent m1 _) (applyEvent m2 _)
            acc1 acc2 inst1 inst2
    | _ => exact pairRel_bytesOfLog cls es m1 m2 acc1 acc2 inst1 inst2

/-- `isWrite`, `addr`, and (for writes) `val` of `bytesOfLog` are independent of the memory,
access counter, and instruction counter. -/
theorem bytesOfLog_meta_indep (cls : AccCls)
    (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m1 m2 : Std.ExtHashMap Nat (BitVec 8)) (acc1 acc2 inst1 inst2 : Nat)
    (j : Nat) (h : j < (bytesOfLog cls log m1 acc1 inst1).length) :
    let b1 := (bytesOfLog cls log m1 acc1 inst1)[j]
    let b2 := (bytesOfLog cls log m2 acc2 inst2)[j]'(by
      rw [← bytesOfLog_length_indep cls log m1 m2 acc1 acc2 inst1 inst2]; exact h)
    b1.isWrite = b2.isWrite ∧ b1.addr = b2.addr ∧ (b1.isWrite = true → b1.val = b2.val) :=
  PairRel.getElem (pairRel_bytesOfLog cls log m1 m2 acc1 acc2 inst1 inst2) j h _

theorem bytesOfLog_atomicLog_get :
    ∀ (ws : List (Addr × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst j : Nat)
      (hj : j < ws.length),
      let b := (bytesOfLog armCls (atomicLog ws) m acc inst)[j]'(by
        rw [bytesOfLog_atomicLog_length]; exact hj)
      b.isWrite = true ∧ b.addr = ws[j].1 ∧ b.val = ws[j].2
  | [], _, _, _, j, hj => (Nat.not_lt_zero j hj).elim
  | w :: ws, m, acc, inst, 0, _ => by
    have hcons : atomicLog (w :: ws) = atomicEvent w :: atomicLog ws := rfl
    simp only [hcons, atomicEvent, bytesOfLog, armCls, bytesOfAccess, writeList]
    refine ⟨rfl, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']
  | w :: ws, m, acc, inst, j + 1, hj => by
    have hcons : atomicLog (w :: ws) = atomicEvent w :: atomicLog ws := rfl
    have hj' : j < ws.length := Nat.lt_of_succ_lt_succ hj
    have ih := bytesOfLog_atomicLog_get ws (applyEvent m (atomicEvent w)) (acc + 1) inst j hj'
    simpa only [hcons, atomicEvent, bytesOfLog, armCls, bytesOfAccess, writeList,
      List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.getElem_cons_succ] using ih

/-! ## Step offset / flatMap indexing helpers -/

/-- Local byte-access index of a non-init step event of `st.toIface`. -/
@[expose] def localIdxOf (st : RunStep) : (st.toIface).evType → Fin (stepObsList st).length
  | e =>
    match st, e with
    | .cycle x, ⟨.inl k, _⟩ => ⟨k.val, by simp [stepObsList]⟩
    | .cycle _, ⟨.inr _, hne⟩ => by simp [Bridge.toIface, toExec, evOf] at hne
    | .atomic _ _, k => ⟨k.val, by simpa [stepObsList] using k.isLt⟩

/-- Inverse of `localIdxOf`: build a step event of `st.toIface` from its local index. -/
@[expose] def ofLocalIdx (st : RunStep) (k : Fin (stepObsList st).length) :
    (st.toIface).evType :=
  match st, k with
  | .cycle x, ⟨n, hn⟩ =>
      ⟨.inl ⟨n, by simpa [stepObsList] using hn⟩, by simp [Bridge.toIface, toExec, evOf]⟩
  | .atomic _ _, ⟨n, hn⟩ => ⟨n, by simpa [stepObsList] using hn⟩

theorem localIdxOf_ofLocalIdx (st : RunStep) (k : Fin (stepObsList st).length) :
    localIdxOf st (ofLocalIdx st k) = k := by
  cases st with
  | cycle x => rcases k with ⟨n, hn⟩; rfl
  | atomic _ ws => rcases k with ⟨n, hn⟩; rfl

theorem ofLocalIdx_localIdxOf (st : RunStep) (e : (st.toIface).evType) :
    ofLocalIdx st (localIdxOf st e) = e := by
  cases st with
  | cycle x =>
    rcases e with ⟨e, hne⟩
    cases e with
    | inl k => rfl
    | inr a => simp [Bridge.toIface, toExec, evOf] at hne
  | atomic _ ws => rcases e with ⟨n, hn⟩; rfl

/-- Locate which step `i` and local offset `k` owns index `n` in `ss.flatMap stepObsList`. -/
@[expose] def locateStep : (ss : List RunStep) → (n : Nat) →
    n < (ss.flatMap stepObsList).length →
    Σ i : Fin ss.length, Fin (stepObsList ss[i]).length
  | [], n, h => (Nat.not_lt_zero n h).elim
  | st :: ss, n, h =>
      if hn : n < (stepObsList st).length then
        ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨n, hn⟩⟩
      else
        let r := locateStep ss (n - (stepObsList st).length) (by
          simp only [List.flatMap_cons, List.length_append] at h; omega)
        ⟨⟨r.1.val + 1, Nat.succ_lt_succ r.1.isLt⟩, r.2⟩

theorem locateStep_spec : ∀ (ss : List RunStep) (n : Nat)
    (h : n < (ss.flatMap stepObsList).length),
    ((ss.take (locateStep ss n h).1.val).flatMap stepObsList).length +
      (locateStep ss n h).2.val = n
  | [], n, h => (Nat.not_lt_zero n h).elim
  | st :: ss, n, h => by
    by_cases hn : n < (stepObsList st).length
    · have hd : locateStep (st :: ss) n h = ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨n, hn⟩⟩ := by
        simp [locateStep, hn]
      rw [hd]; simp
    · have hn' : n - (stepObsList st).length < (ss.flatMap stepObsList).length := by
        simp only [List.flatMap_cons, List.length_append] at h; omega
      have hd : locateStep (st :: ss) n h =
          ⟨⟨(locateStep ss (n - (stepObsList st).length) hn').1.val + 1,
            Nat.succ_lt_succ (locateStep ss (n - (stepObsList st).length) hn').1.isLt⟩,
           (locateStep ss (n - (stepObsList st).length) hn').2⟩ := by
        simp [locateStep, hn]
      rw [hd]
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      have ih := locateStep_spec ss (n - (stepObsList st).length) hn'
      omega

theorem flatMap_offset_lt : ∀ (ss : List RunStep) (i : Fin ss.length)
    (k : Fin (stepObsList ss[i]).length),
    ((ss.take i.val).flatMap stepObsList).length + k.val < (ss.flatMap stepObsList).length
  | [], i, _ => Fin.elim0 i
  | st :: ss, ⟨0, _⟩, k => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add,
      List.flatMap_cons, List.length_append]
    exact Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)
  | st :: ss, ⟨i + 1, hi⟩, k => by
    have ih := flatMap_offset_lt ss ⟨i, Nat.lt_of_succ_lt_succ hi⟩ k
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append] at ih ⊢
    omega

theorem locateStep_of_offset : ∀ (ss : List RunStep) (i : Fin ss.length)
    (k : Fin (stepObsList ss[i]).length),
    locateStep ss (((ss.take i.val).flatMap stepObsList).length + k.val)
      (flatMap_offset_lt ss i k) = ⟨i, k⟩
  | [], i, _ => Fin.elim0 i
  | st :: ss, ⟨0, _⟩, ⟨kv, hkv⟩ => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, locateStep]
    have hk : kv < (stepObsList st).length := hkv
    simp only [hk, ↓reduceDIte]
  | st :: ss, ⟨i + 1, hi⟩, k => by
    have ih := locateStep_of_offset ss ⟨i, Nat.lt_of_succ_lt_succ hi⟩ k
    have hlen : (((st :: ss).take (i + 1)).flatMap stepObsList).length + k.val =
        (stepObsList st).length + (((ss.take i).flatMap stepObsList).length + k.val) := by
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
    have hnot : ¬ ((((st :: ss).take (i + 1)).flatMap stepObsList).length + k.val <
        (stepObsList st).length) := by omega
    have hsub : (((st :: ss).take (i + 1)).flatMap stepObsList).length + k.val -
        (stepObsList st).length = ((ss.take i).flatMap stepObsList).length + k.val := by omega
    have hlt' : (((st :: ss).take (i + 1)).flatMap stepObsList).length + k.val -
        (stepObsList st).length < (ss.flatMap stepObsList).length := by
      rw [hsub]; exact flatMap_offset_lt ss ⟨i, Nat.lt_of_succ_lt_succ hi⟩ k
    have hd : locateStep (st :: ss)
        ((((st :: ss).take (i + 1)).flatMap stepObsList).length + k.val)
        (flatMap_offset_lt (st :: ss) ⟨i + 1, hi⟩ k) =
        ⟨⟨(locateStep ss _ hlt').1.val + 1, Nat.succ_lt_succ (locateStep ss _ hlt').1.isLt⟩,
          (locateStep ss _ hlt').2⟩ := by
      simp only [locateStep, hnot, ↓reduceDIte]
    rw [hd]
    have hrec : locateStep ss _ hlt' = ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, k⟩ := by
      simpa only [hsub] using ih
    rw [hrec]

/-! ## Carrier bijection `fromRunEv` / `toRunEv` -/

/-- Map a step index of `R.toIface` to the corresponding step index of `R`. -/
@[expose] def stepFinOf (R : RunTrace) (i : Fin R.toIface.steps.length) : Fin R.steps.length :=
  ⟨i.val, by simpa [RunTrace.toIface] using i.isLt⟩

/-- Map a step index of `R` to the corresponding step index of `R.toIface`. -/
@[expose] def stepFinTo (R : RunTrace) (i : Fin R.steps.length) : Fin R.toIface.steps.length :=
  ⟨i.val, by simp [RunTrace.toIface]⟩

theorem toIface_step_get (R : RunTrace) (i : Fin R.toIface.steps.length) :
    R.toIface.steps[i] = (R.steps[stepFinOf R i]).toIface := by
  change (R.steps.map RunStep.toIface)[i.val]'(by simpa [RunTrace.toIface] using i.isLt) =
    (R.steps[i.val]'(by simpa [RunTrace.toIface] using i.isLt)).toIface
  exact List.getElem_map _

/-- Extract the local index of a step event of `R.toIface`. -/
@[expose] def runEvLocalIdx (R : RunTrace) (i : Fin R.toIface.steps.length)
    (e : (R.toIface.steps[i]).evType) : Fin (stepObsList R.steps[stepFinOf R i]).length :=
  localIdxOf R.steps[stepFinOf R i] (toIface_step_get R i ▸ e)

/-- Linearized `Fin (runBs R).length` index of a step event of `R.toIface`. -/
@[expose] def toLinIdx (R : RunTrace) (i : Fin R.toIface.steps.length)
    (e : (R.toIface.steps[i]).evType) : Fin (runBs R).length :=
  ⟨stepOffset R i.val + (runEvLocalIdx R i e).val, by
    rw [runObsList_length R, stepOffset_eq_obsLen R i.val]
    exact flatMap_offset_lt R.steps (stepFinOf R i) (runEvLocalIdx R i e)⟩

/-- Map a multi-agent event `Conformance.RunEv R.toIface` to `BEv (runBs R)`. -/
@[expose] def fromRunEv (R : RunTrace) : Conformance.RunEv R.toIface → BEv (runBs R)
  | .init a => .inr a
  | .step i e => .inl (toLinIdx R i e)

/-- Map a linearized event `BEv (runBs R)` to `Conformance.RunEv R.toIface`. -/
@[expose] def toRunEv (R : RunTrace) : BEv (runBs R) → Conformance.RunEv R.toIface
  | .inr a => .init a
  | .inl idx =>
      let r := locateStep R.steps idx.val (by
        change idx.val < (runObsList R).length
        rw [← runObsList_length R]; exact idx.isLt)
      let i' : Fin R.toIface.steps.length := stepFinTo R r.1
      .step i' ((toIface_step_get R i').symm ▸ ofLocalIdx R.steps[r.1] r.2)

theorem fromRunEv_toRunEv (R : RunTrace) (e : BEv (runBs R)) :
    fromRunEv R (toRunEv R e) = e := by
  cases e with
  | inr a => rfl
  | inl idx =>
    simp only [toRunEv, fromRunEv]
    congr 1
    apply Fin.ext
    simp only [toLinIdx, runEvLocalIdx, stepOffset_eq_obsLen]
    have hspec := locateStep_spec R.steps idx.val (by
      change idx.val < (runObsList R).length
      rw [← runObsList_length R]; exact idx.isLt)
    let hp : idx.val < (R.steps.flatMap stepObsList).length := by
      change idx.val < (runObsList R).length
      rw [← runObsList_length R]; exact idx.isLt
    let r := locateStep R.steps idx.val hp
    have hcast : ∀ {a b : Conformance.HwRunStep} (h : a = b) (v : b.evType),
        h ▸ (h.symm ▸ v) = v := fun h _ => by cases h; rfl
    have hloc : localIdxOf R.steps[stepFinOf R (stepFinTo R r.1)]
        (toIface_step_get R (stepFinTo R r.1) ▸ (toIface_step_get R (stepFinTo R r.1)).symm ▸
          ofLocalIdx R.steps[r.1] r.2) = r.2 := by
      exact (congrArg (localIdxOf R.steps[r.1])
        (hcast (toIface_step_get R (stepFinTo R r.1)) (ofLocalIdx R.steps[r.1] r.2))).trans
        (localIdxOf_ofLocalIdx R.steps[r.1] r.2)
    rw [hloc]
    exact hspec

private theorem step_eq_of_heq {R : RunTrace} {i j : Fin R.toIface.steps.length}
    {x : (R.toIface.steps[i]).evType} {y : (R.toIface.steps[j]).evType}
    (hi : i = j) (hx : HEq x y) : Conformance.RunEv.step i x = Conformance.RunEv.step j y := by
  subst hi; cases eq_of_heq hx; rfl

theorem toRunEv_fromRunEv (R : RunTrace) (e : Conformance.RunEv R.toIface) :
    toRunEv R (fromRunEv R e) = e := by
  cases e with
  | init a => rfl
  | step i x =>
    simp only [fromRunEv, toRunEv, toLinIdx]
    have hloc := locateStep_of_offset R.steps (stepFinOf R i) (runEvLocalIdx R i x)
    have hidx : stepOffset R i.val + (runEvLocalIdx R i x).val =
        ((R.steps.take (stepFinOf R i).val).flatMap stepObsList).length +
          (runEvLocalIdx R i x).val := by
      rw [stepOffset_eq_obsLen]; rfl
    have hp : stepOffset R i.val + (runEvLocalIdx R i x).val <
        (R.steps.flatMap stepObsList).length := by
      change stepOffset R i.val + (runEvLocalIdx R i x).val < (runObsList R).length
      rw [← runObsList_length R]; exact (toLinIdx R i x).isLt
    have hloc' : locateStep R.steps (stepOffset R i.val + (runEvLocalIdx R i x).val) hp =
        ⟨stepFinOf R i, runEvLocalIdx R i x⟩ := by
      simpa only [hidx] using hloc
    apply step_eq_of_heq
    · rw [hloc']; exact Fin.ext rfl
    · have h1 : HEq ((toIface_step_get R (stepFinTo R
          (locateStep R.steps (stepOffset R i.val + (runEvLocalIdx R i x).val) hp).1)).symm ▸
          ofLocalIdx
            R.steps[(locateStep R.steps (stepOffset R i.val + (runEvLocalIdx R i x).val) hp).1]
            (locateStep R.steps (stepOffset R i.val + (runEvLocalIdx R i x).val) hp).2)
          (ofLocalIdx
            R.steps[(locateStep R.steps (stepOffset R i.val + (runEvLocalIdx R i x).val) hp).1]
            (locateStep R.steps (stepOffset R i.val + (runEvLocalIdx R i x).val) hp).2) :=
        eqRec_heq _ _
      refine h1.trans ?_
      have hpair : ∀ {r1 r2 : Σ j : Fin R.steps.length, Fin (stepObsList R.steps[j]).length},
          r1 = r2 → HEq (ofLocalIdx R.steps[r1.1] r1.2) (ofLocalIdx R.steps[r2.1] r2.2) := by
        intro r1 r2 h; cases h; exact HEq.rfl
      have h2 := hpair hloc'
      refine h2.trans ?_
      simp only [runEvLocalIdx, ofLocalIdx_localIdxOf]
      exact eqRec_heq _ _

theorem fromRunEv_injective (R : RunTrace) {a b : Conformance.RunEv R.toIface}
    (h : fromRunEv R a = fromRunEv R b) : a = b := by
  rw [← toRunEv_fromRunEv R a, ← toRunEv_fromRunEv R b, h]

theorem toRunEv_injective (R : RunTrace) {a b : BEv (runBs R)}
    (h : toRunEv R a = toRunEv R b) : a = b := by
  rw [← fromRunEv_toRunEv R a, ← fromRunEv_toRunEv R b, h]

/-! ## Step-order and `runBs` element agreement -/

theorem stepOffset_mono (R : RunTrace) {i j : Nat} (hij : i ≤ j) :
    stepOffset R i ≤ stepOffset R j := by
  rw [stepOffset_eq_obsLen, stepOffset_eq_obsLen]
  have h1 : (R.steps.take j).take i = R.steps.take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  calc ((R.steps.take i).flatMap stepObsList).length
    _ ≤ ((R.steps.take i).flatMap stepObsList ++
          ((R.steps.take j).drop i).flatMap stepObsList).length := by
        rw [List.length_append]; exact Nat.le_add_right _ _
    _ = ((R.steps.take j).flatMap stepObsList).length := by
        rw [← List.flatMap_append, ← h1, List.take_append_drop]

theorem stepOffset_succ (R : RunTrace) (i : Fin R.steps.length) :
    stepOffset R (i.val + 1) = stepOffset R i.val + (stepObsList R.steps[i]).length := by
  rw [stepOffset_eq_obsLen, stepOffset_eq_obsLen, List.take_add_one,
    List.getElem?_eq_getElem i.isLt, Option.toList_some, List.flatMap_append, List.length_append]
  simp

theorem toLinIdx_lt_iff (R : RunTrace)
    (i1 i2 : Fin R.toIface.steps.length)
    (e1 : (R.toIface.steps[i1]).evType) (e2 : (R.toIface.steps[i2]).evType) :
    (toLinIdx R i1 e1).val < (toLinIdx R i2 e2).val ↔
      i1.val < i2.val ∨ (i1 = i2 ∧ (runEvLocalIdx R i1 e1).val < (runEvLocalIdx R i2 e2).val) := by
  simp only [toLinIdx]
  constructor
  · intro h
    rcases Nat.lt_trichotomy i1.val i2.val with hlt | heq | hgt
    · exact .inl hlt
    · have hi : i1 = i2 := Fin.ext heq
      subst hi
      exact .inr ⟨rfl, by omega⟩
    · have hle : stepOffset R (i2.val + 1) ≤ stepOffset R i1.val :=
        stepOffset_mono R (Nat.succ_le_of_lt hgt)
      have hsucc := stepOffset_succ R (stepFinOf R i2)
      have hk2 : (runEvLocalIdx R i2 e2).val < (stepObsList R.steps[stepFinOf R i2]).length :=
        (runEvLocalIdx R i2 e2).isLt
      change stepOffset R (i2.val + 1) =
        stepOffset R i2.val + (stepObsList R.steps[stepFinOf R i2]).length at hsucc
      omega
  · rintro (hlt | ⟨rfl, hk⟩)
    · have hle : stepOffset R (i1.val + 1) ≤ stepOffset R i2.val :=
        stepOffset_mono R (Nat.succ_le_of_lt hlt)
      have hsucc := stepOffset_succ R (stepFinOf R i1)
      have hk1 : (runEvLocalIdx R i1 e1).val < (stepObsList R.steps[stepFinOf R i1]).length :=
        (runEvLocalIdx R i1 e1).isLt
      change stepOffset R (i1.val + 1) =
        stepOffset R i1.val + (stepObsList R.steps[stepFinOf R i1]).length at hsucc
      omega
    · omega

/-- Splitting `runBs R` around step `i` to inspect element `toLinIdx R i e`. -/
theorem runBs_at_step (R : RunTrace) (i : Fin R.steps.length) :
    ∃ acc' inst',
      ∀ (k : Fin (stepObsList R.steps[i]).length)
        (hlt : stepOffset R i.val + k.val < (runBs R).length),
        (runBs R)[stepOffset R i.val + k.val]'hlt =
          (bytesOfLog armCls (stepLog R.steps[i]) (memAt R i.val) acc' inst')[k.val]'(by
            rw [bytesOfLog_stepLog_length]; exact k.isLt) := by
  have hsplit : R.steps = R.steps.take i.val ++ [R.steps[i]] ++ R.steps.drop (i.val + 1) := by
    calc R.steps
      _ = R.steps.take i.val ++ R.steps.drop i.val := (List.take_append_drop i.val R.steps).symm
      _ = R.steps.take i.val ++ (R.steps[i] :: R.steps.drop (i.val + 1)) := by
        rw [List.drop_eq_getElem_cons i.isLt]; rfl
      _ = R.steps.take i.val ++ [R.steps[i]] ++ R.steps.drop (i.val + 1) := by simp
  have hlog : runLog R =
      runLog ⟨R.init, R.steps.take i.val⟩ ++ stepLog R.steps[i] ++
        runLog ⟨R.init, R.steps.drop (i.val + 1)⟩ := by
    calc runLog R
      _ = (R.steps.take i.val ++ [R.steps[i]] ++ R.steps.drop (i.val + 1)).flatMap stepLog :=
        congrArg (List.flatMap stepLog) hsplit
      _ = _ := by
        rw [List.flatMap_append, List.flatMap_append]
        simp [runLog]
  obtain ⟨acc1, inst1, h1⟩ := bytesOfLog_append armCls
    (runLog ⟨R.init, R.steps.take i.val⟩ ++ stepLog R.steps[i])
    (runLog ⟨R.init, R.steps.drop (i.val + 1)⟩) R.init 0 0
  obtain ⟨acc', inst', h2⟩ := bytesOfLog_append armCls
    (runLog ⟨R.init, R.steps.take i.val⟩) (stepLog R.steps[i]) R.init 0 0
  refine ⟨acc', inst', fun k hlt => ?_⟩
  let m1 := replayWrites (runLog ⟨R.init, R.steps.take i.val⟩ ++ stepLog R.steps[i]) R.init
  have hbs : runBs R =
      bytesOfLog armCls (runLog ⟨R.init, R.steps.take i.val⟩) R.init 0 0 ++
        bytesOfLog armCls (stepLog R.steps[i]) (memAt R i.val) acc' inst' ++
        bytesOfLog armCls (runLog ⟨R.init, R.steps.drop (i.val + 1)⟩) m1 acc1 inst1 := by
    change bytesOfLog armCls (runLog R) R.init 0 0 = _
    rw [hlog, h1, h2]; rfl
  have hleft : stepOffset R i.val + k.val <
      (bytesOfLog armCls (runLog ⟨R.init, R.steps.take i.val⟩) R.init 0 0 ++
        bytesOfLog armCls (stepLog R.steps[i]) (memAt R i.val) acc' inst').length := by
    simp only [List.length_append, bytesOfLog_stepLog_length, stepOffset]
    exact Nat.add_lt_add_left k.isLt _
  rw [List.getElem_of_eq hbs hlt, List.getElem_append_left hleft]
  simp only [stepOffset]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

/-! ## Event metadata agreement between `runBaseEv R.toIface` and `evOfT` on `asTrace R` -/

private theorem stepBaseEv_cast (n : Nat) {s1 s2 : Conformance.HwRunStep} (h : s1 = s2)
    (x : s1.evType) :
    Conformance.stepBaseEv n s1 x = Conformance.stepBaseEv n s2 (h ▸ x) := by
  cases h; rfl

private theorem localIdxOf_cast {s1 s2 : RunStep} (h : s1 = s2) (x : s1.toIface.evType) :
    (localIdxOf s1 x).val = (localIdxOf s2 (congrArg RunStep.toIface h ▸ x)).val := by
  cases h; rfl

private theorem stepBaseEv_agree_aux (R : RunTrace) (i : Fin R.toIface.steps.length)
    (st : RunStep) (hst : R.steps[stepFinOf R i] = st) (y : st.toIface.evType)
    (acc' inst' : Nat)
    (hki : (runBs R)[stepOffset R i.val + (localIdxOf st y).val]'(by
      rw [runObsList_length R, stepOffset_eq_obsLen R i.val]
      have hlt := flatMap_offset_lt R.steps (stepFinOf R i)
        ⟨(localIdxOf st y).val, by rw [hst]; exact (localIdxOf st y).isLt⟩
      exact hlt) =
      (bytesOfLog armCls (stepLog st) (memAt R i.val) acc' inst')[(localIdxOf st y).val]'(by
        rw [bytesOfLog_stepLog_length]; exact (localIdxOf st y).isLt)) :
    let idx : Fin (runBs R).length := ⟨stepOffset R i.val + (localIdxOf st y).val, by
      rw [runObsList_length R, stepOffset_eq_obsLen R i.val]
      exact flatMap_offset_lt R.steps (stepFinOf R i)
        ⟨(localIdxOf st y).val, by rw [hst]; exact (localIdxOf st y).isLt⟩⟩
    let evM := Conformance.stepBaseEv i.val st.toIface y
    let evL := evOfT (memFn R.init) (runObs R) (.inl idx)
    evM.isW = evL.isW ∧ evM.isR = evL.isR ∧ evM.isExplicit = true ∧ evM.isTag = false ∧
    evM.loc = evL.loc ∧ evM.size = 1 ∧ evM.val = evL.val := by
  cases st with
  | cycle c =>
    rcases y with ⟨e0, hne⟩
    cases e0 with
    | inr a => simp [Bridge.toIface, toExec, evOf] at hne
    | inl k =>
      have hloc_val : (localIdxOf (.cycle c) ⟨.inl k, hne⟩).val = k.val := rfl
      have hmeta := bytesOfLog_meta_indep armCls c.log (memAt R i.val) c.mem acc' 0 inst' 0
        k.val (by
          rw [bytesOfLog_length_indep armCls c.log (memAt R i.val) c.mem acc' 0 inst' 0]
          exact k.isLt)
      have hobs_eq : runObs R ⟨stepOffset R i.val + k.val, by
          rw [runObsList_length R, stepOffset_eq_obsLen R i.val]
          exact flatMap_offset_lt R.steps (stepFinOf R i)
            ⟨k.val, by rw [hst]; simp [stepObsList]⟩⟩ = c.obs k := by
        have hstep_some : R.steps[i.val]? = some (.cycle c) := by
          change R.steps[(stepFinOf R i).val]? = some (.cycle c)
          rw [List.getElem?_eq_getElem (stepFinOf R i).isLt]; exact congrArg some hst
        obtain ⟨hk_lt, hobs⟩ := runObs_cycle_eq R i.val c hstep_some k
        exact hobs
      have hk_len : k.val < (bytesOfLog armCls c.log (memAt R i.val) acc' inst').length := by
        rw [bytesOfLog_length_indep armCls c.log (memAt R i.val) c.mem acc' 0 inst' 0]
        exact k.isLt
      have hki' : (runBs R)[(⟨stepOffset R i.val + k.val, by
          rw [runObsList_length R, stepOffset_eq_obsLen R i.val]
          exact flatMap_offset_lt R.steps (stepFinOf R i)
            ⟨k.val, by rw [hst]; simp [stepObsList]⟩⟩ : Fin (runBs R).length)] =
          (bytesOfLog armCls c.log (memAt R i.val) acc' inst')[k.val]'hk_len := hki
      dsimp only
      simp only [hloc_val, Conformance.stepBaseEv, RunStep.toIface, evOfT, hki']
      rcases hmeta with ⟨hw_eq, ha_eq, hv_eq⟩
      by_cases hw : c.bs[k.val].isWrite = true
      · have hw1 : (bytesOfLog armCls c.log (memAt R i.val) acc' inst')[k.val].isWrite = true :=
          hw_eq.trans hw
        have hv1 : (bytesOfLog armCls c.log (memAt R i.val) acc' inst')[k.val].val =
            c.bs[k.val].val := hv_eq hw1
        simp [Bridge.toIface, toExec, evOf, evVal, Event.isW, Event.isR, hw, hw1, ha_eq, hv1]
      · have hwf : c.bs[k.val].isWrite = false := Bool.eq_false_iff.2 hw
        have hw1 : (bytesOfLog armCls c.log (memAt R i.val) acc' inst')[k.val].isWrite = false :=
          hw_eq.trans hwf
        simp [Bridge.toIface, toExec, evOf, obsIface, Event.isW, Event.isR, hwf, hw1, ha_eq,
          hobs_eq]
  | atomic who ws =>
    have hat := bytesOfLog_atomicLog_get ws (memAt R i.val) acc' inst' y.val y.isLt
    have hki' : (runBs R)[(⟨stepOffset R i.val + y.val, by
        rw [runObsList_length R, stepOffset_eq_obsLen R i.val]
        exact flatMap_offset_lt R.steps (stepFinOf R i)
          ⟨y.val, by rw [hst]; simpa [stepObsList] using y.isLt⟩⟩ : Fin (runBs R).length)] =
        (bytesOfLog armCls (atomicLog ws) (memAt R i.val) acc' inst')[y.val]'(by
          rw [bytesOfLog_atomicLog_length]; exact y.isLt) := hki
    dsimp only
    simp [Conformance.stepBaseEv, RunStep.toIface, localIdxOf, evOfT, hki', hat.1, hat.2.1,
      hat.2.2, Event.isW, Event.isR]; exact ⟨rfl, rfl⟩

/-- Exact event metadata agreement between `Conformance.runBaseEv R.toIface e` and the linearized
`evOfT (memFn R.init) (runObs R) (fromRunEv R e)` on `isW`, `isR`, `isExplicit`, `isTag`, `loc`,
`size`, and `val`. -/
theorem runBaseEv_agree (R : RunTrace) (e : Conformance.RunEv R.toIface) :
    let evM := Conformance.runBaseEv R.toIface e
    let evL := evOfT (memFn R.init) (runObs R) (fromRunEv R e)
    evM.isW = evL.isW ∧ evM.isR = evL.isR ∧ evM.isExplicit = true ∧ evM.isTag = false ∧
    evM.loc = evL.loc ∧ evM.size = 1 ∧ evM.val = evL.val := by
  cases e with
  | init a =>
    simp [Conformance.runBaseEv, RunTrace.toIface, fromRunEv, evOfT, Event.isW, Event.isR]
  | step i x =>
    obtain ⟨acc', inst', hget⟩ := runBs_at_step R (stepFinOf R i)
    have hbase : Conformance.runBaseEv R.toIface (.step i x) =
        Conformance.stepBaseEv i.val (R.steps[stepFinOf R i]).toIface
          (toIface_step_get R i ▸ x) :=
      stepBaseEv_cast i.val (toIface_step_get R i) x
    dsimp only
    rw [hbase]
    let y : (R.steps[stepFinOf R i]).toIface.evType := toIface_step_get R i ▸ x
    exact stepBaseEv_agree_aux R i (R.steps[stepFinOf R i]) rfl y
      acc' inst' (hget (runEvLocalIdx R i x) (toLinIdx R i x).isLt)

/-! ## `RealizesRunV2` metadata & `rf` transport (`ValidSrc`) -/

theorem runEv_W_iff {v : Variant} {R : RunTrace} {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ex.W e ↔ isWr (fromRunEv R e) = true := by
  have h := runBaseEv_agree R e
  show (ex.ev e).isW = true ↔ _
  rw [hr.1, h.1]
  exact W_iffT (memFn R.init) (runObs R) (src (runBs R)) (fromRunEv R e)

theorem runEv_R_iff {v : Variant} {R : RunTrace} {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (e : Conformance.RunEv R.toIface) :
    ex.R e ↔ isWr (fromRunEv R e) = false := by
  have h := runBaseEv_agree R e
  show (ex.ev e).isR = true ↔ _
  rw [hr.1, h.2.1]
  exact R_iffT (memFn R.init) (runObs R) (src (runBs R)) (fromRunEv R e)

theorem runEv_locRel_iff {v : Variant} {R : RunTrace}
    {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hr : Conformance.RealizesRunV2 v R.toIface ex) (a b : Conformance.RunEv R.toIface) :
    ex.locRel v a b ↔ locOf (fromRunEv R a) = locOf (fromRunEv R b) := by
  have ha := runBaseEv_agree R a
  have hb := runBaseEv_agree R b
  have hta : (evOfT (memFn R.init) (runObs R) (fromRunEv R a)).loc =
      some (locOf (fromRunEv R a)) := by
    cases fromRunEv R a <;> simp [evOfT, locOf]
  have htb : (evOfT (memFn R.init) (runObs R) (fromRunEv R b)).loc =
      some (locOf (fromRunEv R b)) := by
    cases fromRunEv R b <;> simp [evOfT, locOf]
  unfold CandidateExec.locRel
  rw [hr.1]
  split
  · simp only [Event.overlapsLoc, ha.2.2.2.2.1, hb.2.2.2.2.1, ha.2.2.2.2.2.1, hb.2.2.2.2.2.1,
      hta, htb, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h1, h2⟩; exact BitVec.eq_of_toNat_eq (by omega)
    · intro heq; rw [heq]; omega
  · simp only [Event.sameExactLoc, ha.2.2.2.2.1, hb.2.2.2.2.1, hta, htb, beq_iff_eq]

/-- Transport the existential `rf` of a multi-agent `RealizesRunV2` execution `ex` to a read-source
function `linSrc` on the linearized carrier `BEv (runBs R)`. -/
noncomputable def linSrc {v : Variant} (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex) :
    Fin (runBs R).length → BEv (runBs R) := by
  classical
  exact fun k =>
    if hk : (runBs R)[k].isWrite = false then
      have hR : ex.R (toRunEv R (.inl k)) := by
        rw [runEv_R_iff hr, fromRunEv_toRunEv]; exact hk
      fromRunEv R (Classical.choose (hr.2.2.2.2.2.2.2.2.2.2.1 _ hR))
    else .inl k

/-- For every read byte `k`, `ex.rf` relates `toRunEv R (linSrc R ex hr k)` to
`toRunEv R (.inl k)`. -/
theorem linSrc_rf {v : Variant} (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex)
    (k : Fin (runBs R).length) (hk : (runBs R)[k].isWrite = false) :
    ex.rf (toRunEv R (linSrc R ex hr k)) (toRunEv R (.inl k)) := by
  classical
  unfold linSrc
  simp only [hk, ↓reduceDIte, toRunEv_fromRunEv]
  exact Classical.choose_spec (hr.2.2.2.2.2.2.2.2.2.2.1 _ (by
    rw [runEv_R_iff hr, fromRunEv_toRunEv]; exact hk))

/-- **B3 conclusion**: the transported source choice `linSrc R ex hr` is a `Thread.ValidSrc` for
`asTrace R` (so `(asTrace R).exec (linSrc R ex hr)` is well-formed and a `SinglePEExec`). -/
theorem linSrc_validSrc {v : Variant} (R : RunTrace)
    (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunV2 v R.toIface ex) :
    ValidSrc (memFn R.init) (runObs R) (linSrc R ex hr) := by
  have hwf := hr.2.2.2.2.2.2.2.2.2.2.2.2
  have hrfval := hr.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hrf := linSrc_rf R ex hr k hk
    have hW := (hwf.rf_type _ _ hrf).1
    rwa [runEv_W_iff hr, fromRunEv_toRunEv] at hW
  · intro k hk
    have hrf := linSrc_rf R ex hr k hk
    have hL := (hwf.rf_type _ _ hrf).2.2
    rw [runEv_locRel_iff hr, fromRunEv_toRunEv, fromRunEv_toRunEv] at hL
    exact hL
  · intro k hk
    have hrf := linSrc_rf R ex hr k hk
    have hW : isWr (linSrc R ex hr k) = true := by
      have h := (hwf.rf_type _ _ hrf).1
      rwa [runEv_W_iff hr, fromRunEv_toRunEv] at h
    have hv := hrfval _ _ hrf
    have ha := runBaseEv_agree R (toRunEv R (linSrc R ex hr k))
    have hb := runBaseEv_agree R (toRunEv R (.inl k))
    rw [hr.1, ha.2.2.2.2.2.2, hb.2.2.2.2.2.2, fromRunEv_toRunEv, fromRunEv_toRunEv] at hv
    have hwa : (evOfT (memFn R.init) (runObs R) (linSrc R ex hr k)).val =
        (wVal (memFn R.init) (linSrc R ex hr k)).zeroExtend 64 := by
      cases hw' : linSrc R ex hr k with
      | inr a => rfl
      | inl j =>
        rw [hw'] at hW
        have hW' : (runBs R)[j.val].isWrite = true := hW
        simp [evOfT, wVal, hW']
    rw [hwa] at hv
    simp only [evOfT, hk, Bool.false_eq_true, ↓reduceIte] at hv
    exact zext_inj hv

end CertiFFI.Card.Rules.Std.MemModel.Bridge
