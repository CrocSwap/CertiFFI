/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Writes

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
set_option autoImplicit false

/-- One previous user step from the allocator to the caller's continuation.
Use projected user registers on both sides, including a parked return. -/
def gotBlock (r : LaunchRecord) (a : IscRt) (left : List RunStep) : Prop :=
  ∃ st ∈ left, st.pre.regs.PSTATE.EL = 0#2 ∧
    InRange (r.base + allocOff) Facts.allocSmallCoreSize (userRegs st.pre).pc ∧
    (userRegs st.pre).pc ≠ r.base + isCanonicalOff + 104#64 ∧
    (userRegs st.post).pc = r.base + isCanonicalOff + 104#64 ∧
    (userRegs st.post).gpr 0 = a.blk

/-- Allocator header, thread and page metadata and the stack reserve.
Writing the payload also requires an earlier allocation return. -/
def iscWrites (r : LaunchRecord) (e : IscE Scalar) (a : IscRt) (left : List RunStep) (v : VA) : Prop :=
  InRange (e.sp0 - BitVec.ofNat 64 iscDepth) iscDepth v ∨
  InRange (a.tls + 32#64) 8 v ∨ InRange (a.pg + 8#64) 24 v ∨ InRange a.blk 8 v ∨
  (gotBlock r a left ∧ InRange a.blk 40 v)

theorem iscStable (r : LaunchRecord) (e : IscE Scalar) (a : IscRt) :
    StableWrites (iscWrites r e a) := by
  rintro xs ys inc v ⟨q,h,tag⟩
  refine ⟨q,?_,tag⟩
  rcases h with h|h|h|h|⟨⟨st,mem,_,reg,ne,pc,x⟩,hit⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  obtain ⟨u,hu,el,pre,post⟩ := inc.priorPost mem
  refine .inr (.inr (.inr (.inr ⟨⟨u,hu,el,?_⟩,hit⟩)))
  rw [← pre,← post]
  exact ⟨reg,ne,pc,x⟩

/-- Uninterrupted entry claim for each warm allocator description of the
same input state. XI.runtime supplies such a description. -/
def IscProgress : Prop :=
  ∀ r e k s, XI r e k s → ∀ a, Warm a r e s →
    progress r.main 140 e.ret (iscWrites r e a) (fun t =>
      t.regs.gpr[0].setWidth 8 = iscRes e.a ∧
      CertiFFI.Card.CardFrame r.os.space (iscFv r e.pa e.sp0) (fun _ => False) iscDepth
        k (userSide s) k (userSide t)) k s

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
