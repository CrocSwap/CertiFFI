/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.DemoProbe.Function.TotalLayout
public import CertiFFI.Programs.DemoProbe.Function.Inhabited

@[expose] public noncomputable section
namespace CertiFFI.Programs.DemoProbe.Function.Fixture
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Demo.total
set_option autoImplicit false
set_option maxRecDepth 16000

def arrayPlan := Layout.plan (fun _ => image.totalPC) (fun _ => width) [listing]

theorem arrayLoaded (n : BitVec 64) :
    Loaded image arrayPlan (Platform.env (array n) 8 0x3000) := by
  refine Layout.placed (base := fun _ => image.totalPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) ?_ (by decide +kernel)
  intro i hi
  change i < 8 at hi
  refine ⟨i,hi,?_,?_⟩
  · change (0x48#64 + 0#64) + BitVec.ofNat 64 (4 * i) = _
    rw [BitVec.add_zero, BitVec.ofNat_add]
  change (ops i).encode = Platform.word (array 0) i
  have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases8 with h|h|h|h|h|h|h|h <;> subst i <;> decide +kernel

theorem emptyInput : Input (Platform.state (array 0)) [] :=
  ⟨rfl, by change 128 + 8 * 0 ≤ 2^55; decide, by rfl, fun i hi => by cases hi⟩

theorem oneInput : Input (Platform.state (array 1)) [7] := by
  refine ⟨rfl, by change 128 + 8 * 1 ≤ 2^55; decide, by rfl, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  change ReadOK (Platform.state (array 1)) (initial (Platform.state (array 1))).V 128 8 7
  refine ⟨?_, ?_, by decide⟩
  · intro j hj
    change Translate.el0ReadByte? (seeReset (@SynCore.stS (array 1))) (BitVec.ofNat 64 128 + BitVec.ofNat 64 j) = _
    rw [SynCore.seeReset_stS (d := array 1), ← BitVec.ofNat_add, (Platform.readByte (d := array 1) rfl _ (by omega)).1]
    have eq : ∀ k : Fin 8, (array 1).pageByte (128+k.val) = (7#64).extractLsb' (8*k.val) 8 := by decide +kernel
    exact congrArg some (eq ⟨j,hj⟩)
  · intro j hj
    change IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset (@SynCore.stS (array 1))) (BitVec.ofNat 64 128 + BitVec.ofNat 64 j)
    rw [SynCore.seeReset_stS (d := array 1), ← BitVec.ofNat_add]
    exact Platform.normalLeaf (d := array 1) rfl _ (by omega)

end CertiFFI.Programs.DemoProbe.Function.Fixture
end
