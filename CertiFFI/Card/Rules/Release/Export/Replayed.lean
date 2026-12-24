/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.FetchOnlyDefs
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.Exec
import IsaWitness.Release.Export.MemModelC2
import IsaWitness.Std.MemModel.Export.InstructionData.DRFSC
import IsaWitness.Std.MemModel.Export.InstructionData.SinglePE

/-! Memory-model conformance of one thread whose reads return the latest
earlier write in the trace, or the starting memory. Loads and stores are allowed. -/

public section
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel
set_option autoImplicit false

private theorem lastW_ge {bs : List BAcc} (a : Addr) (k : Fin bs.length)
    (hw : bs[k].isWrite = true) (ha : bs[k].addr = a) :
    ∀ n, k.val < n → n ≤ bs.length → ∃ j, lastW bs a n = some j ∧ k.val ≤ j.val
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, le => by
    have hn : n < bs.length := le
    simp only [lastW, hn, ↓reduceDIte]
    split
    · exact ⟨_, rfl, Nat.le_of_lt_succ h⟩
    · rename_i no
      refine lastW_ge a k hw ha n ?_ (Nat.le_of_succ_le le)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | eq
      · exact lt
      · have same : k = ⟨n, hn⟩ := Fin.ext eq
        subst same
        exact absurd ⟨hw, ha⟩ no

/-- A read's source in `toExec` is never a later write. -/
private theorem src_before {bs : List BAcc} {i j : Fin bs.length}
    (h : (.inl j : BEv bs) = src bs i) : j.val < i.val := by
  unfold src at h
  split at h
  · rename_i k hk
    cases h
    exact (lastW_spec bs hk).1
  · cases h

/-- The replay execution of any byte trace is sequential. -/
theorem toExec_sequential (v : Variant) {bs : List BAcc} (m : Addr → BitVec 8) :
    SinglePE.Sequential v (toExec bs m) := by
  have wf := toExec_wellFormed (bs := bs) v m
  constructor
  · intro a b ha hb _ wa _ wb _ loc _
    obtain ⟨i, rfl⟩ := (isPE_iff m a).mp ha
    obtain ⟨j, rfl⟩ := (isPE_iff m b).mp hb
    constructor
    · rintro ⟨_, _, _, lt⟩
      exact ⟨i, j, rfl, rfl, lt⟩
    · rintro ⟨i', j', ei, ej, lt⟩
      cases ei
      cases ej
      exact ⟨(W_iff m _).mp wa, (W_iff m _).mp wb, (locRel_iff v m _ _).mp loc, lt⟩
  · rintro r w _ _ _ _ ⟨i, j, rfl, rfl, lt⟩ _ ⟨i', eq, _, from_⟩
    cases eq
    exact Nat.lt_asymm lt (src_before from_)
  · intro r w _ _ _ _ rmw rf
    obtain ⟨i, j, rfl, rfl, lt⟩ := (wf.rmw_type r w rmw).2.2.1
    obtain ⟨i', eq, _, from_⟩ := rf
    cases eq
    exact Nat.lt_asymm lt (src_before from_)
  · intro r _ hr
    exact (toExec_singlePE v m).rf_total r hr
  · rintro w₁ w₂ r _ hw _ _ ⟨k, i, rfl, rfl, lt⟩ _ ⟨i', eq, _, rfl⟩ co
    cases eq
    have addr : bs[k].addr = bs[i].addr := co.2.2.1.symm.trans (src_isWr i).2
    obtain ⟨j, last, le⟩ := lastW_ge bs[i].addr k ((W_iff m _).mp hw) addr i lt
      (Nat.le_of_lt i.isLt)
    have source : src bs i = .inl j := by
      unfold src
      rw [last]
    rw [source] at co
    exact Nat.not_lt_of_le le co.2.2.2

/-- The observations are the bytes Sail read. -/
@[expose] def Replayed (x : HwTrace) : Prop := x.bs.map rv = obsList x

theorem Replayed.at {x : HwTrace} (h : Replayed x) (i : Fin x.bs.length)
    (read : x.bs[i].isWrite = false) : x.obs i = x.bs[i].val := by
  have e := congrArg (fun l => l[i.val]?) h
  have hi : i.val < x.bs.length := i.isLt
  simp only [Fin.getElem_fin] at read
  simpa [obsList, rv, hi, read] using e.symm

/-- One in-range thread trace that observes Sail's bytes has a consistent
execution, for every variant. The trace may load and store. Translation-table
writes must stay apart from the bytes the program accesses. -/
theorem Replayed.realizes (v : Variant) (x : HwTrace) (seen : Replayed x)
    (walk : CoveredTTW armCls x.log) (range : ∀ e ∈ x.log, InRange e) :
    ∃ ex : CandidateExec (toIface x).carrier,
      Conformance.RealizesTraceV2 v (toIface x) ex ∧ Cat.Consistent v ex := by
  let m := memFn x.mem
  have wf : (toExec x.bs m).WellFormed v := toExec_wellFormed v m
  have one := toExec_singlePE (bs := x.bs) v m
  refine ⟨toExec x.bs m, ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, one.rf_val, wf⟩,
    one.rf_total⟩, SinglePE.singlePE_sequential_implies_consistent v _ one wf
      (toExec_sequential v m)⟩
  intro e
  change BEv x.bs at e
  change evOf m e = if (evOf m e).isR then {evOf m e with val := obsIface x e} else evOf m e
  split
  · rename_i read
    cases e with
    | inr a => simp [evOf, Event.isR] at read
    | inl i =>
      have rd : x.bs[i].isWrite = false := (R_iff m (.inl i)).mp read
      have value : evVal m (.inl i) = x.obs i :=
        (exec_val_ttw x.log x.mem walk range i).trans (seen.at i rd).symm
      simp only [evOf, obsIface, value]
  · rfl

/-- C2 for any family of such traces. Each trace has one thread. -/
theorem Replayed.conforms (C : ChipMemConfig) (E : Conformance.HwTrace → Prop)
    (h : ∀ tr, E tr → ∃ x : HwTrace, tr = toIface x ∧ Replayed x ∧
      CoveredTTW armCls x.log ∧ ∀ e ∈ x.log, InRange e) :
    Conformance.ConformsTraceV2 C E := by
  intro tr ht
  obtain ⟨x, rfl, seen, walk, range⟩ := h tr ht
  exact seen.realizes C.variant x walk range

/-- `HwISA` against the trace's own memory already says that the observations are Sail's bytes. -/
theorem Replayed.ofHwISA {α : Type} {p : IsaWitness.Std.Kit.Closure.M α} {x : HwTrace}
    {s : IsaWitness.Std.Kit.Closure.St} (h : HwISA p x s x.mem) : Replayed x := h.2.1

open IsaWitness.Std.Kit.Closure (M St)

/-- Record a successful Sail run. The observations are the bytes it read.
`side` asks that every byte of a classified read is present in memory. -/
theorem Replayed.hwISA {p : M Unit} {s t : St} (run : p s = .ok () t)
    (side : Side armCls s.mem s.mem (t.events.toList.drop s.events.size)) (single : Prop) :
    ∃ tr : HwTrace, tr.mem = s.mem ∧ tr.log = t.events.toList.drop s.events.size ∧
      tr.singleThreaded = single ∧ Replayed tr ∧ HwISA p tr s s.mem := by
  let es := t.events.toList.drop s.events.size
  let tr : HwTrace :=
    ⟨es, s.mem, fun i => (bytesOfLog armCls es s.mem 0 0)[i].val, single⟩
  have seen : Replayed tr := by
    apply rv_eq_obs_of
    intro i _
    rfl
  refine ⟨tr, rfl, rfl, rfl, seen, ?_, seen, side⟩
  change newEvents s (p s) = es
  rw [run]
  rfl

/-- Presence for a log without stores: every byte of a classified read is in memory. -/
theorem side_of_present {es : List Sail.ConcurrencyInterfaceV1.Event} {m : Mem}
    (h : ∀ e ∈ es, match e with
      | .memRead pa n _ kd _ => (armCls kd).isSome → ∀ i, i < n → (m.get? (pa + i)).isSome
      | .memWrite _ _ _ _ _ _ => False
      | _ => True) : Side armCls m m es := by
  induction es with
  | nil => exact True.intro
  | cons e es ih =>
    have tail := ih (fun z hz => h z (.tail _ hz))
    have he := h e (.head _)
    cases e with
    | memWrite => exact False.elim he
    | memRead pa n a kd b =>
      refine ⟨?_, tail⟩
      cases kd with
      | AK_ifetch u => exact fun _ _ => rfl
      | _ =>
        dsimp only
        split
        · rename_i some_
          exact fun i hi => ⟨he some_ i hi, he some_ i hi⟩
        · exact fun _ _ => rfl
    | _ => exact ⟨True.intro, tail⟩

end CertiFFI.Card.Rules.Std.MemModel.Bridge
