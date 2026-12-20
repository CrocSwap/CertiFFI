/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Reference
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeCoverage

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Walk (Visits Table cycleEdge)
open IsaWitness.Std (State)
set_option autoImplicit false

open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem
variable {r : LaunchRecord} {P : VA → Prop} {k : LinuxK} {s : State} {i : Nat} {p : RunStep}

theorem XA.reference {e : Alloc.Ent} (x : XA r P e k s) (hi : i < 27)
    (cur : (allocTable e).At s i p.pre) (edge : cycleEdge r.main k p .user k) :
    Reference P p (Alloc.warmWord i) := by
  apply Reference.ofReady cur.cur.ready edge (x.valid.low i hi)
  intro j hj
  apply x.covers
  refine .inl ⟨4 * i + j,?_,?_⟩
  · change 4 * i + j < 108
    omega
  · change e.pcAt i + _ = _
    rw [pcAt_lt e hi,BitVec.add_assoc,← BitVec.ofNat_add]

theorem XF.reference {e : FreeObj.Ent} (x : XF r P e k s) (hi : i < 30)
    (cur : (freeTable e).At s i p.pre) (edge : cycleEdge r.main k p .user k) :
    Reference P p (FreeObj.words i) := by
  apply Reference.ofReady cur.cur.ready edge (x.valid.low i hi)
  intro j hj
  apply x.covers
  change freeWork e (e.pcAt i + _)
  rcases pathWord e hi with ⟨pc,bound,_⟩ | ⟨pc,bound,_⟩
  · exact .inl ⟨4 * FreeObj.idx i + j,by omega,
      by rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]⟩
  · exact .inr (.inl ⟨4 * (FreeObj.idx i - 100) + j,by omega,
      by rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]⟩)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
