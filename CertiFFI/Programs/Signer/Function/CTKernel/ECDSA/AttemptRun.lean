/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptTail
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Join the attempt from entry to the RET instruction. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

variable {α : Type} [FieldLaw Fp] {b fe : BitVec 64}

def Result (s : State) (v : StateSnap) (d k m : Octets) (pt : AffPt Fp) (u : StateSnap) : Prop :=
  Restored v u ∧ ∃ (a : GeVal) (t : StateSnap), GeCanonical a ∧ a.toAffPt = pt ∧
    At76 s v d k m a t ∧ u.V = outputMem v t (a.y.d0.setWidth 32)
      (scFromBytes (encoded a.x)).1 (lowValue (rawS d k m a))

theorem finishAttempt {pt : AffPt Fp} (mach : Machine E base sc b fe)
    (access : AttemptAccess E s v)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (h : Signed s v d k m pt t) :
    Contract E (pcAt base 76) (pcAt base 119) (atSnap s t)
      (holds s (BeforeRet v (Result s v d k m pt))) := by
  obtain ⟨a,ca,eq,h⟩ := h
  have rd := firstWord (a := a) (t := t) h.affine.y
  rw [show t.sp + 32#64 + 32#64 = t.sp + 64#64 by bv_omega] at rd
  obtain ⟨u,run,lr,rest,mem⟩ := tailRun mach.code mach.output access h.frame sep
    (a.y.d0.setWidth 32) (scFromBytes (encoded a.x)).1 (lowValue (rawS d k m a)) rd h.r h.sig
  exact establish (t := u) run ⟨lr,rest,a,t,ca,eq,h,mem⟩

theorem attemptRun {c : Call} {nonce : Bytes 32}
    (mach : Machine E base sc b fe) (curve : Curve α)
    (access : AttemptAccess E c.s₀ v) (args : AttemptArgs c nonce v)
    (table : TableView c.s₀ v (tableAddress b)) :
    Contract E (pcAt base 0) (pcAt base 119) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v (Result c.s₀ v (input c.a.sk) (input nonce) (input c.a.msg)
        (curve.embed (smul curve.law (scFromBytes (input nonce)).1.val curve.G))))) := by
  refine Contract.seq (throughLow mach curve access args table) (fromHolds ?_)
  exact fun _ h => finishAttempt mach access args.dstSep h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
