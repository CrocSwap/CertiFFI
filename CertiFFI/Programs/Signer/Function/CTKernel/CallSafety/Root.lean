/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Grants
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryAccess

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Layout
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Access
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Machine OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- X3 always holds its pointer value. Only the optional grant is guarded.
The upper half of X4 stays unrestricted. -/
structure RootGrants (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage)
    (s : State) : Prop where
  stack : ByteBudget (imageEnv L a img) s (a.sp0 - 4128#64) 4128
  stackRead : ReadGrant s (a.sp0 - 4128#64) 4128
  stackWrite : WriteGrant (imageEnv L a img) s (a.sp0 - 4128#64) 4128
  output : WriteGrant (imageEnv L a img) s a.sig65 65
  key : ReadGrant s a.sk 32
  message : ReadGrant s a.msg 32
  optional : a.hasNdata ≠ 0#32 → ReadGrant s a.ndata 32
  table : ReadGrant s (firstRow L) (15 * 72)
  args : s.regs.gpr[0] = a.sig65 ∧ s.regs.gpr[1] = a.sk ∧ s.regs.gpr[2] = a.msg ∧
    s.regs.gpr[3] = a.ndata ∧ s.regs.gpr[4].truncate 32 = a.hasNdata
  sp : s.regs.SP_EL0 = a.sp0
  lr : s.regs.gpr[30] = a.ret

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State}

theorem rootGrants (x : CtSignX L a img F sk msg nd r k s)
    (acc : OSWitness.Standard.EntryY.AccessOK (ctFullScope L a) k s) : RootGrants L a img s := by
  have budget := x.stack (E := imageEnv L a img) acc rfl
  have grant {b : VA} {n : Nat} (pos : 0 < n) (cap : n ≤ 4128)
      (span : ∀ j < n, ctDataScope L a (b + BitVec.ofNat 64 j)) : ReadGrant s b n := by
    have lo := x.system.disjoint.low_half _ (.inr (span 0 pos))
    simp at lo
    exact readGrant x.mappedData (by omega) span
  have out : ReadGrant s a.sig65 65 := grant (by decide) (by decide)
    (fun j hj => .inr (.inr (.inr ⟨j,hj,rfl⟩)))
  refine ⟨budget, readGrant x.mappedData budget.low (fun j hj => .inr (.inl ⟨j,hj,rfl⟩)),
    writeGrant budget, ⟨out.toNormal, fun j hj => x.storeByte acc (.inr ⟨j,hj,rfl⟩), ?_⟩,
    grant (by decide) (by decide) (fun j hj => .inr (.inr (.inl (.inl ⟨j,hj,rfl⟩)))),
    grant (by decide) (by decide) (fun j hj => .inr (.inr (.inl (.inr (.inl ⟨j,hj,rfl⟩))))),
    fun flag => grant (by decide) (by decide)
      (fun j hj => .inr (.inr (.inl (.inr (.inr ⟨flag,j,hj,rfl⟩))))),
    grant (by decide) (by decide) (fun j hj => .inl (rowScope L j hj)),
    ⟨x.user.x0,x.user.x1,x.user.x2,x.user.x3,x.user.x4⟩,x.user.sp,x.user.link⟩
  rintro q ⟨j,hj,tag⟩
  exact ⟨_,show ctWriteScope a (a.sig65 + BitVec.ofNat 64 j) from .inr ⟨j,hj,rfl⟩,tag⟩

end CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Layout
end
