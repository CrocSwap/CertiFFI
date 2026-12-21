/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedKeys
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopePre

/-! The envelope preserves the loaded table when saving the frame and DIT. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Linux IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State}

theorem entryTable (x : CtSignX L a img F sk msg nd r k s)
    (c : Envelope.Call) (same : c.s₀ = s) (sp : c.init.sp = a.sp0)
    (view : c.init.V = el0ReadByte? s) (base sha : BitVec 64)
    (loc : tablePtr sha = L.rodataBase + BitVec.ofNat 64 L.sha256KOff)
    (bytes : ∀ i, i < 256 → img.rodataByte (L.sha256KOff + i) = keyByte i) :
    TableAt (c.inner base) sha := by
  have range (i : Nat) (hi : i < 256) : L.sha256KOff + i < L.rodataLen := by
    have := L.sha256K_in
    omega
  have scope (i : Nat) (hi : i < 256) : ctRodataScope L (tablePtr sha + BitVec.ofNat 64 i) := by
    rw [loc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨_,range i hi,rfl⟩
  have sep (i : Nat) (hi : i < 256) : c.outside (tablePtr sha + BitVec.ofNat 64 i) := by
    unfold Envelope.Call.outside Envelope.Call.bottom Envelope.Call.sp
    rw [sp,show a.sp0 - 32#64 - 4096#64 = a.sp0 - 4128#64 by bv_omega]
    apply Nat.le_of_not_gt
    intro h
    apply x.system.disjoint.stack_rodata _ _ (scope i hi)
    exact ⟨_,h,by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; bv_omega⟩
  refine ⟨?_,fun i hi => Envelope.outsideInner base (sep i hi)⟩
  intro i hi
  change ReadOK c.s₀ (c.inner base).init.V _ 4 _
  rw [same]
  constructor
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Envelope.innerSame base (sep _ (by omega)),view,
      loc,BitVec.add_assoc,← BitVec.ofNat_add,x.user.rodataBytes _ (range _ (by omega)),
      bytes _ (by omega),keyByteAt i j hj]
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact x.normal (.inl (scope _ (by omega)))
  · have := x.system.disjoint.low_half _ (.inr (.inl (scope (4 * i) (by omega))))
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
