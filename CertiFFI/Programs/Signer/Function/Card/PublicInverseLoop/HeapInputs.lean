/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef.Spec

@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std (State)

/-- One concrete byte map and heap at a caller boundary, shared by all reads.
The roots, private regions and pages are those of this heap. -/
def HeapAt {α : Type} (heap : Heap α) (m : ByteMap) (s : State) : Prop :=
  LowVAs (Push.bytesOf' heap) ∧ Mirrors s m (Push.bytesOf' heap) ∧ heap.Related (machOf s m)

/-- The allocation entry before selecting warm or empty. Keep the caller
decomposition explicit so that a different heap cannot supply the guard. -/
def AllocInput {α : Type} (heap : Heap α) (m : ByteMap) (s : State)
    (root : Root) (tail : List Root) (pg : Page) (rest : List Page) (spec : ScalarCtor α) : Prop :=
  LowVAs (Push.bytesOf' heap) ∧ Mirrors s m (Push.bytesOf' heap) ∧
    Alloc.Entry heap root tail pg rest spec (machOf s m) s.regs.SP_EL0 (Alloc.tpidr s)

/-- The existing cold-release entry before selecting local, retire or remote.
In particular the tail must already reside in slots at this call. -/
def ReleaseInput {α : Type} (heap : Heap α) (m : ByteMap) (s : State) (mapSlot : BitVec 64)
    (pg : Page) (rest : List Page) (target : Cell α) (cells : List (Cell α)) (value : α)
    (owner : Root) (tail : List Root) : Prop :=
  LowVAs (Push.bytesOf' heap) ∧ Mirrors s m (Push.bytesOf' heap) ∧
    DecRef.Entry heap pg rest target cells value owner tail (machOf s m) s.regs.SP_EL0 mapSlot

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
