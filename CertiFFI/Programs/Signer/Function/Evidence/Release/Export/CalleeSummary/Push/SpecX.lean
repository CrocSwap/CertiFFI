/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.Spec
/-!
# `Release.Export.CalleeSummary.Push.SpecX`: push post and path guards, alias-safe (D2309 Ph3)

**Supersedes `Push.Pushed`, `Push.Shared` and `Push.OpenShared` (boss GO 20:21Z; retired, never
to be cited).** `Pushed` quantifies over every entry reading of `s`, and `Entry` does not fix
the target's borrowed credits: `CountsRelated` ties the header `rc` to owned credits only. So
an entry state whose `X0` cell has `rc = 1` and some other register or stack word equal to `X0`
also has a reading with a borrowed root on the target in `tail`. At that reading `Pushed` must
keep the borrowed root (pinning the result cell to the target's id) and also make the result
`Exclusive` (no borrowed credit): unsatisfiable, while the machine takes the in-place fast path.
`Shared` (`¬ Exclusive`) is a ghost guard that misfiles such states as the copy path.

Here: `PushedX` is `Pushed`'s conclusion for every *exclusive* entry reading on low VAs (the
caller's own reading is exclusive: it holds the only owned reference; and low, as `PreAt`'s; the
trace's view facts are for low VAs only). The guards test what the machine tests,
the header word `rc` (`lean_is_exclusive`: `m_rc == 1`) and room: `FastX`, `NoRoom`, `SharedX`
cover every entry reading, and `Fast` implies `FastX` (`TwoRun.CalleeSummary.Push.Guards`). Defs
only: the facts about them are library lemmas.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

/-- The target's header reference count, as the machine reads it (`ldr w, [x0]`). -/
def rcOf (target : BCell) (M : Mach) : BitVec 32 := (Header.read target.base M).rc

/-- The fast path, as the machine tests it: spare capacity and header `rc = 1`. -/
def FastX : Guard := fun heap target rest owner tail value M sp =>
  Entry heap target rest owner tail value M sp ∧ target.size < target.spec.capacity ∧
    rcOf target M = 1#32

/-- The copy path, as the machine tests it: header `rc ≠ 1`. -/
def SharedX : Guard := fun heap target rest owner tail value M sp =>
  Entry heap target rest owner tail value M sp ∧ rcOf target M ≠ 1#32

/-- **The push post** (every path): for every *exclusive* low entry reading of `s`, some heap
related at `t` (mirrored on its bytes) holds the result `X0` as an exclusive live ByteArray with
`value ++ [byte s]`, and keeps every other cell (`rest`) and every caller root (`tail`).
Tag scope (D2473): every heap byte VA is `KitMem.Untagged` (`LowVAs`); caller pointers with a
nonzero TBI tag are out of scope. -/
def PushedX (s t : State) : Prop :=
  ∀ (heap : BHeap) (target : BCell) (rest : List BCell) (owner : Root) (tail : List Root)
    (value : List (BitVec 8)) (m : ByteMap),
    LowVAs (bytesOf heap.geometry) → Mirrors s m (bytesOf heap.geometry) →
    Entry heap target rest owner tail value (machOf s m) s.regs.SP_EL0 →
    target.Exclusive heap.geometry.roots →
    ∃ (heap' : BHeap) (cell : BCell) (m' : ByteMap),
      LowVAs (bytesOf heap'.geometry) ∧ Mirrors t m' (bytesOf heap'.geometry) ∧
      heap'.Related (machOf t m') ∧ cell ∈ heap'.cells ∧ t.regs.gpr[0] = cell.base ∧
      cell.phase = .live (value ++ [byte s]) ∧ cell.spec.IsByteArray ∧
      cell.Exclusive heap'.geometry.roots ∧
      (∀ c, c ∈ rest → c ∈ heap'.cells) ∧ (∀ r, r ∈ tail → r ∈ heap'.geometry.roots)

section Open
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **OPEN (push, no room)**: the growth path returns with `PushedX`. Never a hypothesis. -/
def OpenNoRoomX (C : Summary) : Prop := Open I hI real inv C (PreAt NoRoom) PushedX

/-- **OPEN (push, shared)**: the copy path (`rc ≠ 1`) returns with `PushedX`. Never a
hypothesis. -/
def OpenSharedX (C : Summary) : Prop := Open I hI real inv C (PreAt SharedX) PushedX

end Open
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
