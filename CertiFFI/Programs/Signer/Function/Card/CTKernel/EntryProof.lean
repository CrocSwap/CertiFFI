/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryRun
public import CertiFFI.Card.Walk.OpStepSys
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Slices
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Post

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel
open KernelLayout
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

/-- A snapshot for the generated envelope, with no constraint on incoming flags. -/
def entrySnap (s : State) : SysSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, s.regs.PSTATE.DIT, s.regs.PSTATE.SSBS, el0ReadByte? s⟩

theorem entrySnap_at (s : State) : atSysSnap s (entrySnap s) s :=
  ⟨⟨.refl _,rfl,rfl,True.intro,fun q _ => IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s q⟩,rfl,rfl,rfl⟩

theorem cardByte {n : Nat} (b : Bytes n) (i : Fin n) :
    BitVec.ofNat 8 (b.val.get! i.val).toNat = (byte b i).toBitVec := by
  rw [ECDSA.byte_get]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (byte b i).toBitVec.isLt)

private theorem logicalByte {v : VA} {b : BitVec 8} {t : State} {u : SysSnap}
    (snap : atSysSnap s u t) (low : v.toNat < 2^48) (read : u.V v = some b) :
    r.os.space.content k (userSide t) v = some b := by
  have h := snap.1.2.2.2.2 v (show v.toNat < 2^55 by omega)
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,read] at h
  change (el0ReadByte? t v <|> r.os.space.stored k v) = some b
  rw [h]
  rfl

variable {t : State} {u : SysSnap} {n N : Nat} {es : EcdsaSpec} {ctx : Bytes 200}

/-- Lift the envelope's concrete register and byte results to the E1 and ABI
postconditions. The region frame covers tagged twins outside the write scope. -/
theorem CtSignX.post (x : CtSignX L a img F sk msg nd r k s)
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model)
    (w : E.writes = ctWriteScope a) (run : Run E n s t) (snap : atSysSnap s u t)
    (el : t.regs.PSTATE.EL = 0#2) (sp : u.sp = s.regs.SP_EL0)
    (regs : ∀ i : Fin 31, 19 ≤ i.val → u.g[i.val] = s.regs.gpr[i.val])
    (clear : ∀ i < 4096, u.V (a.sp0 - 4128#64 + BitVec.ofNat 64 i) = some 0#8)
    (slot : ∀ i < 8, u.V (a.sp0 - 16#64 + BitVec.ofNat 64 i) = some 0#8)
    (zero : ∀ i : Fin 31, 1 ≤ i.val → i.val ≤ 18 → u.g[i.val] = 0#64)
    (flags : u.fl = some 6#4)
    (output : ∃ b : Bytes 65, SHA.Buffer u.V a.sig65 b ∧
      ECDSA.Finish es ⟨ctx,sk,msg,nd⟩ u.g[0] b) :
    CtSignPost r L a es (nonceRfc6979_as_nonceCallee rc) ctx sk msg nd k s k t := by
  obtain ⟨b,buffer,finish⟩ := output
  have g := snap.1.2.1
  have dis := x.system.disjoint
  have bit : ECDSA.Finish es ⟨ctx,sk,msg,nd⟩ t.regs.gpr[0] b := by rw [g]; exact finish
  refine bit.post rc ?_ ?_ ?_ (runFrame dis w run)
  · intro i
    rw [cardByte]
    exact logicalByte snap (dis.low_half _ (.inr (.inr (.inr (.inr ⟨i.val,i.isLt,rfl⟩))))) (buffer i)
  · refine ⟨?_,?_,?_,?_,run.extra.2.1,run.extra.2.2.1.trans x.user.ssbs⟩
    · intro i hi
      exact logicalByte snap (dis.low_half _ (.inr (.inr (.inl ⟨i,by omega,rfl⟩)))) (clear i hi)
    · intro i hi
      apply logicalByte snap _ (slot i hi)
      apply dis.low_half
      refine .inr (.inr (.inl ⟨4112 + i,by omega,?_⟩))
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · intro i hi
      rw [g]
      exact zero i hi.1 hi.2
    · have fl := snap.1.2.2.2.1
      rw [flags] at fl
      exact fl
  · refine runABI x.env.level el run (snap.1.2.2.1.trans sp) ?_
    intro i hi
    rw [g]
    exact regs i hi

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
