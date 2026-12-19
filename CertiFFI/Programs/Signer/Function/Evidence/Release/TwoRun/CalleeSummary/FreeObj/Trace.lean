/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.TraceImage
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.TraceMemory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.TraceInv
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Inv
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Trace
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
/-!
# `Release.TwoRun.CalleeSummary.FreeObj.Trace`: the v2 free path's trace invariant (D2507)

`Ent.Ok e`, ported from `DecRef.Ent.Ok`. It has:
- the guards: a constructor tag (`< 0xf5`), a mapped page owned by this thread, `used >= 2`;
- the alignment and low-half range of the header, the page metadata and the two map slots;
- neither code image written;
- each load's value in the view at its step (`Reads`).

`Inv e s0 k s` is `DecRef.Inv` over the two v2 images (`lean_free_object`, 29 words; `mi_free`,
21 words), with the five `b.cond` flags (`Conds`). There is no frame and `SP_EL0` is constant.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

namespace Ent
variable (e : Ent)

end Ent

/-- Off the flag steps the flag conditions are vacuous. -/
theorem Conds.off {k : Nat} {s : State} (h3 : k ≠ 3) (h5 : k ≠ 5) (h7 : k ≠ 7) (h21 : k ≠ 21)
    (h27 : k ≠ 27) (h28 : k ≠ 28) : Conds k s :=
  ⟨fun h => absurd h h3, fun h => absurd h h5, fun h => absurd h h7, fun h => absurd h h21,
    fun h => absurd h h27, fun h => absurd h h28⟩

/-- Every store range lies below `2 ^ 56` (D2473: modulo-tag footprints are exact there). -/
theorem Ent.stores_bound (e : Ent) (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.aLo
  have := h.pgLo
  intro r hr
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> bv_omega

/-- On an untagged address, a store's modulo-tag footprint is its exact one. -/
theorem Ent.inFootX_of_inFoot (e : Ent) (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores)
    {q : BitVec 64} (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) :
    KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
