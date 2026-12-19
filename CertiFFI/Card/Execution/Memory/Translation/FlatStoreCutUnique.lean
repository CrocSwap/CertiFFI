/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicFailFrame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CutUniqueV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.OrderedCutV3
public import IsaWitness.Release.Export.UserReadMap

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Memory.Translation
set_option autoImplicit false

theorem accBytes_eq_map_flatAccessBytes (L : List (Bool × BitVec 64 × Nat)) :
    accBytes L = (flatAccessBytes L).map (fun b => (b.1, some b.2.toNat)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [accBytes, flatAccessBytes, List.flatMap_cons, List.map_append, List.map_map]
    exact congrArg (_ ++ ·) ih

theorem accBytes_storeRanges_nodup (start : Nat) (ns : List Nat) (fit : start + ns.sum ≤ 2 ^ 64) :
    (accBytes (storeRanges start ns)).Nodup := by
  rw [accBytes_eq_map_flatAccessBytes]
  have inj : Function.Injective (fun b : Bool × BitVec 64 => (b.1, some b.2.toNat)) := by
    intro a b h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 (BitVec.eq_of_toNat_eq h.2)
  unfold List.Nodup
  exact List.Pairwise.map _ (fun a b hab e => hab (inj e)) (storeRanges_nodup start ns fit)

/-- The cut point of a store-range access is unique at fixed endpoints (V3). -/
theorem storeRanges_cut_unique {s t : State} {start : Nat} {ns : List Nat} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (fit : start + ns.sum ≤ 2 ^ 64)
    (h1 : MemFaultCutV3 s t (storeRanges start ns) n W)
    (h2 : MemFaultCutV3 s t (storeRanges start ns) m V) :
    n = m :=
  h1.cut_unique (accBytes_storeRanges_nodup start ns fit) h2

end CertiFFI.Card.Execution.Memory.Translation
