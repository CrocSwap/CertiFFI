/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.TimedRows
public import CertiFFI.Card.Interrupt.Allowed
public import CertiFFI.Card.Rules.Release.Export.SeeResetView

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open OpStep
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

/-- A scoped, aligned buffer at the start of a function. -/
structure ScopedBuffer (P : VA → Prop) (b : VA) (n : Nat) : Prop where
  aligned : b.toNat % 8 = 0
  covers : ∀ j < n, P (b + BitVec.ofNat 64 j)

theorem ScopedBuffer.atVisit {P : VA → Prop} {b : VA} {n : Nat}
    (buf : ScopedBuffer P b n) (v : Entry.Site) (mapped : Holds v (.normal b n))
    (off len : Nat) (fit : off + len ≤ n) (al : off % 8 = 0) :
    SpanAt P (b + BitVec.ofNat 64 off) len 8 := by
  have full : SpanAt P b n 8 := ⟨mapped.1,buf.aligned,buf.covers⟩
  apply full.narrow off fit rfl
  have := full.low
  have := buf.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

/-- A load preserves the symbolic byte view across the timed instruction. -/
theorem cleanOfSnapshots {p : RunStep} {s : State} {g g' sp sp' fl fl' V}
    {P : VA → Prop} {addr : VA} {n a : Nat} (span : SpanAt P addr n a)
    (pre : atState s g sp fl V p.pre) (post : atState s g' sp' fl' V p.post) :
    CleanSpan p addr n := by
  apply CleanSpan.ofView span
  intro q lo
  have h := (pre.2.2.2.2 q lo).trans (post.2.2.2.2 q lo).symm
  rw [CertiFFI.Card.Rules.Release.Export.SeeResetView.el0ReadByte?_seeReset,
    CertiFFI.Card.Rules.Release.Export.SeeResetView.el0ReadByte?_seeReset] at h
  exact h

theorem readOfSnapshots {p : RunStep} {s : State} {g g' sp sp' fl fl' V}
    {P : VA → Prop} {addr : VA} {n a : Nat} {data : BitVec (n * 8)}
    (span : SpanAt P addr n a)
    (pre : atState s g sp fl V p.pre) (post : atState s g' sp' fl' V p.post)
    (read : ReadOK s V addr n data) :
    Access.Read p addr n := by
  refine ⟨?_,fun j hj => pre.1.normal (read.normal j hj),cleanOfSnapshots span pre post⟩
  intro j hj
  rw [pre.2.2.2.2 _ ?_,read.bytes j hj]
  · rfl
  · unfold CertiFFI.Card.Rules.Release.Export.KitMem.Untagged
    have := read.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

end CertiFFI.Card.Walk
end
