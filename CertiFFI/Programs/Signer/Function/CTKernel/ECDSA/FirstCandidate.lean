/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InnerContract

/-! A key in range reaches the first attempt with the RFC6979 candidate in memory.
This prefix needs neither of the attempt and verification bodies. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Card Walk.OpStep Walk.Region
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192

variable {E : Env} {base scalar : BitVec 64} {c : Call} {tab : Table}

theorem Key.accept (im : Image E base) (range : Key.InRange c) :
    Contract E (pcAt base 18) (pcAt base 21)
      (holds c.s₀ (Key.Tested c)) (holds c.s₀ (Key.Accepted c)) := by
  apply fromHolds
  intro t h
  obtain ⟨ov,z,val,one,ok,valid,accepts⟩ := h.result
  have flag := Key.reject base t.g t.sp t.fl t.V ov z val one ok
  have k : Key.Kept c (block2_out base t.g t.sp t.fl t.V) :=
    h.toKept.pass rfl rfl (fun j lo _ _ => Key.branchRegs base t.g t.sp t.fl t.V j lo)
  exact establish (block2_fall E im.good im.det c.s₀ base t.g t.sp t.fl t.V
    im.code ⟨trivial⟩ (branchLow im 41 (by decide) (by decide +kernel)) (flag.trans (accepts range)))
    (show Key.Accepted c _ from ⟨k,valid (accepts range)⟩)

theorem firstCandidate (pr : Program E base scalar c tab) (a : Start E c)
    (p : Permissions E c) (valid : Key.Valid c) (range : Key.InRange c) :
    Contract E (pcAt base 0) (pcAt base 31) (atSnap c.s₀ c.init)
      (holds c.s₀ (Generated c 0)) := by
  refine Contract.seq (keyTest pr a p valid) (Contract.seq (Key.accept pr.image range) ?_)
  exact Contract.seq (Key.seedRound pr.image a pr.init
    (fun _ v => Key.initialCalls p pr.init pr.leaves v)) (generate pr.image a pr.next)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
