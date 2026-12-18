/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvcFetch64

public section
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Rules.Release.Export.Svc64
set_option autoImplicit false

private theorem other {w : BitVec 32} (svc : IsSvcWord w = true) (m x : BitVec 32)
    (cover : m &&& 0xff000000#32 = 0xff000000#32)
    (apart : x &&& 0xff000000#32 ≠ 0xd4000000#32) :
    w &&& m ≠ x := by
  intro eq
  have hi := congrArg (fun z => z &&& 0xff000000#32) (beq_iff_eq.mp svc)
  rw [BitVec.and_assoc] at hi
  apply apart
  rw [← eq,BitVec.and_assoc,cover]
  exact hi

theorem valid {w : BitVec 32} (svc : IsSvcWord w = true) :
    WordOK357S w ∧ EsbWord w = false := by
  have sys := other svc 0xffc00000#32 0xd5000000#32 rfl (by decide)
  have pair := other svc 0xffc00000#32 0xd5400000#32 rfl (by decide)
  have ldx := other svc 0xffff0000#32 0xc87f0000#32 rfl (by decide)
  have gva := other svc 0xffffffe0#32 0xd50b7460#32 rfl (by decide)
  have gzva := other svc 0xffffffe0#32 0xd50b7480#32 rfl (by decide)
  have esb : w ≠ 0xd503221f#32 := by intro h; subst w; contradiction
  refine ⟨⟨⟨?_,?_,?_⟩,fun eq => (other svc _ _ rfl (by decide) eq).elim,
    fun eq => (other svc _ _ rfl (by decide) eq).elim⟩,?_⟩
  · simp [ImpDefSysWord,sys,pair]
  · simp [LdxpOverlap128Word,ldx]
  · simp [SysTagZeroWord,gva,gzva]
  · simp [EsbWord,esb]

#print axioms valid
end CertiFFI.Card.Rules.Release.Export.Svc64
