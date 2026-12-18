/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.FetchOnly

/-! A nonempty walk and fetch, with a nonempty singleton execution predicate. -/
public section
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Std.MemModel.Bridge
namespace CertiFFI.Card.Rules.Release.Export.D2049.FetchOnlyW
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

private def sample : HwTrace :=
  ⟨[.memRead 0 8 none (.AK_ttw ()) false, .memRead 8 4 none (.AK_ifetch ()) false],
    ∅, fun _ => 0, True⟩

private theorem ok : ∀ e ∈ sample.log, FetchOnly e := by
  simp [sample, FetchOnly, Thread.armCls]

theorem w_covered : ∃ e, FetchOnly e :=
  ⟨.memRead 8 4 none (.AK_ifetch ()) false, fetchOnly_scope.2.1⟩

theorem w_log : ∃ es : List Sail.ConcurrencyInterfaceV1.Event, ∀ e ∈ es, FetchOnly e :=
  ⟨sample.log, ok⟩

theorem w_variant_log : ∃ (_ : Variant) (x : HwTrace), ∀ e ∈ x.log, FetchOnly e :=
  ⟨Variant.el0Mixed, sample, ok⟩

open IsaWitness.Std.Kit.Closure (M St)

theorem w_logged_run : ∃ (p : M Unit) (s t : St), p s = .ok () t ∧
    ∀ e ∈ t.events.toList.drop s.events.size, FetchOnly e := by
  let s : St := { (default : St) with events := #[] }
  let t := { s with events := sample.log.toArray }
  refine ⟨fun _ => .ok () t, s, t, rfl, ?_⟩
  change ∀ e ∈ sample.log.toArray.toList.drop 0, FetchOnly e
  simpa using ok

theorem w_conforms : ∃ (_ : ChipMemConfig) (E : Conformance.HwTrace → Prop),
    ∀ tr, E tr → ∃ x : HwTrace, tr = toIface x ∧ ∀ e ∈ x.log, FetchOnly e := by
  refine ⟨⟨Variant.el0Mixed, ?_⟩, (· = toIface sample), fun _ eq => ⟨sample, eq, ok⟩⟩
  simp [Variant.Admissible, Variant.el0Mixed, Variant.el0Default]

end CertiFFI.Card.Rules.Release.Export.D2049.FetchOnlyW
