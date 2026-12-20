/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Geometry

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State} {m : Main.Ent}

theorem stackFoot (sp : 8256 ≤ m.sp.toNat ∧ m.sp.toNat ≤ 2^55)
    {q : VA} (hit : m.foot q) :
    (m.sp - 8256#64).toNat ≤ q.toNat ∧ q.toNat < m.sp.toNat := by
  obtain ⟨x,hx,i,hi,rfl⟩ := hit
  simp only [Main.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hi ⊢ <;> omega

theorem stackRead {b v : VA}
    (sp : 8256 ≤ m.sp.toNat ∧ m.sp.toNat ≤ 2^55)
    (frame : OwnWritesView s t (TagClosed m.foot))
    (word : Seal.WordAt s b v) (low : b.toNat + 8 ≤ 2^55)
    (outside : Apart (m.sp - 8256#64,8256) (b,8)) :
    BytesAt (userMem t) b v := by
  intro i hi
  have lo := lowAdd low i hi
  refine (frame _ (lowBit lo) (tagMiss (fun y h => Nat.lt_of_lt_of_le (stackFoot sp h).2 sp.2)
    lo ?_)).trans (wordBytes word i hi)
  intro hit
  have pos := stackFoot sp hit
  simp only [Apart,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at outside pos
  omega

theorem allocInput (g : Geometry a e) (warm : Warm a r e s)
    (req : t.regs.gpr[0] = 40#64) (sp : m.sp = e.sp0)
    (frame : OwnWritesView s t (TagClosed m.foot)) :
    AllocWords (allocArgs r a t) := by
  have bound : 8256 ≤ m.sp.toNat ∧ m.sp.toNat ≤ 2^55 := sp.symm ▸ g.sp
  obtain ⟨_,tls,slot,pg,blk,st,ss,spg,sb,_⟩ := g
  constructor <;> try rw [slotEq r a req]
  all_goals simp only [allocArgs]
  · exact stackRead bound frame warm.counter (by simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
      (by rw [sp]; simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at st ⊢; omega)
  · exact stackRead bound frame warm.heap (by simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
      (by rw [sp]; simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at st ⊢; omega)
  · exact stackRead bound frame warm.selected slot (by rwa [sp])
  · exact stackRead bound frame warm.head (by simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
      (by rw [sp]; simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at spg ⊢; omega)
  · exact stackRead bound frame warm.next (by omega)
      (by rw [sp]; simp only [Apart] at sb ⊢; omega)
  · exact bytesLow (stackRead bound frame warm.count (by simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
      (by rw [sp]; simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at spg ⊢; omega))

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
