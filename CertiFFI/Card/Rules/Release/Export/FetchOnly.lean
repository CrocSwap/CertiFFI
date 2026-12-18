/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.Exec
import IsaWitness.Std.MemModel.Export.Core

public section
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel
set_option autoImplicit false
/-- A fetch or walk log with no classified reads and no writes, including
failed writes. The address bounds remain a separate InRange obligation. -/
@[expose] def FetchOnly : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memRead _ _ _ kd _ => armCls kd = none
  | .memWrite _ _ _ _ _ _ => False
  | _ => True

theorem FetchOnly.covered {e : Sail.ConcurrencyInterfaceV1.Event} (h : FetchOnly e) :
    Covered armCls e := by
  cases e <;> first | exact True.intro | exact False.elim h

theorem FetchOnly.side {es : List Sail.ConcurrencyInterfaceV1.Event}
    (h : ∀ e ∈ es, FetchOnly e) (m : Mem) : Side armCls m m es := by
  induction es generalizing m with
  | nil => exact True.intro
  | cons e es ih =>
    have tail := ih (fun z hz => h z (.tail _ hz))
    have he := h e (.head _)
    cases e with
    | memRead pa n a kd b =>
      change armCls kd = none at he
      cases kd <;> simp [Side, he, tail]
    | _ => simp [Side, tail]

theorem FetchOnly.bytes {es : List Sail.ConcurrencyInterfaceV1.Event}
    (h : ∀ e ∈ es, FetchOnly e) (m : Mem) (acc inst : Nat) :
    bytesOfLog armCls es m acc inst = [] := by
  induction es generalizing m acc inst with
  | nil => rfl
  | cons e es ih =>
    have he := h e (.head _)
    have tail := ih (fun z hz => h z (.tail _ hz))
    cases e with
    | memRead pa n a kd b =>
      change armCls kd = none at he
      cases kd <;> simp only [bytesOfLog, he, tail]
    | memWrite => exact False.elim he
    | _ => simp [bytesOfLog, tail]

/-- A log containing only unclassified reads has initial writes and no
PE events in the byte execution. Observations on reads have empty domain. -/
theorem FetchOnly.realizes (v : Variant) (x : HwTrace) (h : ∀ e ∈ x.log, FetchOnly e) :
    ∃ ex : CandidateExec (toIface x).carrier,
      Conformance.RealizesTraceV2 v (toIface x) ex ∧ Cat.Consistent v ex := by
  have empty : x.bs = [] := FetchOnly.bytes h x.mem 0 0
  have noIndex (i : Fin x.bs.length) : False := by
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (congrArg List.length empty))
  let m := memFn x.mem
  let ex := toExec x.bs m
  have noRead (r : BEv x.bs) : ¬ ex.R r := by
    intro hr
    cases r with
    | inl i => exact noIndex i
    | inr a => cases (R_iff m (.inr a)).mp hr
  have noPE (e : BEv x.bs) : ¬ SinglePE.isPE ex e := by
    intro hp
    obtain ⟨i, _⟩ := (isPE_iff m e).mp hp
    exact noIndex i
  have wf : ex.WellFormed v := toExec_wellFormed v m
  refine ⟨ex, ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, wf⟩, ?_⟩, ?_⟩
  · intro e
    change BEv x.bs at e
    cases e with
    | inl i => exact False.elim (noIndex i)
    | inr a => rfl
  · intro w r hr
    exact False.elim (noRead r (wf.rf_type w r hr).2.1)
  · intro r hr
    exact False.elim (noRead r hr)
  · refine SinglePE.singlePE_sequential_implies_consistent v ex
      (toExec_singlePE v m) wf ?_
    constructor
    · exact fun a _ ha => False.elim (noPE a ha)
    · exact fun r _ _ hr => False.elim (noRead r hr)
    · exact fun r _ _ hr => False.elim (noRead r hr)
    · exact fun r _ hr => False.elim (noRead r hr)
    · exact fun _ _ r _ _ _ hr => False.elim (noRead r hr)

/-- C2 for any family of projected traces satisfying the log restriction.
The trace family may contain several runs. This is C2 for the empty data
execution. The model omits instruction fetches and translation walks here,
so it establishes neither fetch coherence nor walk ordering. Code immutability
and coherent fetch still require separate image and deployment evidence. -/
theorem FetchOnly.conforms (C : ChipMemConfig) (E : Conformance.HwTrace → Prop)
    (h : ∀ tr, E tr → ∃ x : HwTrace, tr = toIface x ∧ ∀ e ∈ x.log, FetchOnly e) :
    Conformance.ConformsTraceV2 C E := by
  intro tr ht
  obtain ⟨x, rfl, ok⟩ := h tr ht
  exact FetchOnly.realizes C.variant x ok

open IsaWitness.Std.Kit.Closure (M St)

/-- Complete a successful Sail run with no classified data accesses. The
observation function has empty domain, as shown by `FetchOnly.bytes`. -/
theorem FetchOnly.hwISA {p : M Unit} {s t : St} (run : p s = .ok () t)
    (scope : ∀ e ∈ t.events.toList.drop s.events.size, FetchOnly e) (single : Prop) :
    ∃ tr : HwTrace, tr.mem = s.mem ∧ tr.log = t.events.toList.drop s.events.size ∧
      tr.singleThreaded = single ∧ HwISA p tr s s.mem := by
  let es := t.events.toList.drop s.events.size
  let tr : HwTrace := { log := es, mem := s.mem, obs := fun _ => 0, singleThreaded := single }
  refine ⟨tr,rfl,rfl,rfl,?_,?_,FetchOnly.side scope s.mem⟩
  · change newEvents s (p s) = es
    rw [run]
    rfl
  · change (bytesOfLog armCls es s.mem 0 0).map rv = obsList tr
    rw [FetchOnly.bytes scope]
    have hempty : tr.bs = [] := FetchOnly.bytes scope s.mem 0 0
    symm
    apply List.eq_nil_of_length_eq_zero
    simp [obsList, hempty]

/-- Both reads in a fetch with a translation walk are in scope. An explicit
read or a hardware update of a descriptor requires further evidence. -/
theorem fetchOnly_scope :
    FetchOnly (.memRead 0 8 none (.AK_ttw ()) false) ∧
    FetchOnly (.memRead 8 4 none (.AK_ifetch ()) false) ∧
    (¬ FetchOnly (.memRead 0 8 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) false)) ∧
    (¬ FetchOnly (.memWrite 0 8 none (.AK_ttw ()) (some 0#64) none)) := by
  simp [FetchOnly, armCls]

end CertiFFI.Card.Rules.Std.MemModel.Bridge
