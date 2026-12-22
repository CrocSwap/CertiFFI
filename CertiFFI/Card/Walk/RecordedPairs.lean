/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ReplayAccess

/-! Recover retirement permissions at the symbolic address of a block step.
The bounds on the access come from the step's own memory proof. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open OpStep Region
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

def noAccess : Shape → Bool
  | .noData => true
  | _ => false

theorem noAccess_sound {x : Shape} (h : noAccess x = true) : x = .noData := by
  cases x <;> first | rfl | contradiction

variable {P : VA → Prop} {E : Env} {p : RunStep} {s : State}
  {g g' : Vector (BitVec 64) 31} {sp sp' : BitVec 64} {fl fl' : Option (BitVec 4)}
  {V : Bytes} {rn : BitVec 5} {off : BitVec 64} {n : Nat}

theorem ScopedBuffer.slice {b : VA} {m : Nat} (buf : ScopedBuffer P b m)
    (j len : Nat) (fit : j + len ≤ m) (al : j % 8 = 0) :
    ScopedBuffer P (b + BitVec.ofNat 64 j) len := by
  constructor
  · have := buf.aligned
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact buf.covers _ (by omega)

theorem readVisit {data : BitVec (n * 8)}
    (pre : atState s g sp fl V p.pre) (post : atState s g' sp' fl' V p.post)
    (stack : stackOK sp rn) (buf : ScopedBuffer P (baseOf g sp rn + off) n)
    (rd : ReadOK s V (baseOf g sp rn + off) n data) :
    Access.Valid E P p ⟨rn,off,n,false,none⟩ 8 := by
  have span : SpanAt P (baseOf g sp rn + off) n 8 := ⟨rd.low,buf.aligned,buf.covers⟩
  refine ⟨by rw [pre.2.2.1]; exact stack,by decide,?_,?_⟩
  · unfold Access.addr
    rw [pre.2.1,pre.2.2.1]
    exact span
  · change Access.Read p (baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 rn + off) n
    rw [pre.2.1,pre.2.2.1]
    exact readOfSnapshots span pre post rd

theorem writeVisit (pre : atState s g sp fl V p.pre)
    (stack : stackOK sp rn) (buf : ScopedBuffer P (baseOf g sp rn + off) n)
    (wr : WriteNormalOK E s (baseOf g sp rn + off) n) :
    Access.Valid E P p ⟨rn,off,n,true,none⟩ 8 := by
  refine ⟨by rw [pre.2.2.1]; exact stack,by decide,?_,?_⟩
  · unfold Access.addr
    rw [pre.2.1,pre.2.2.1]
    exact ⟨wr.access.low,buf.aligned,buf.covers⟩
  · change WriteNormalOK E p.pre (baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 rn + off) n
    rw [pre.2.1,pre.2.2.1]
    exact ⟨⟨wr.access.carry pre.1,wr.inW⟩,fun i hi => pre.1.normal (wr.normal i hi)⟩

end CertiFFI.Card.Walk
end
