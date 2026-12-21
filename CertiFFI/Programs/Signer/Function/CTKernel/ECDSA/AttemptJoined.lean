/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptLow
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Compose the arithmetic calls with the point stage. -/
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

def Signed (s : State) (v : StateSnap) (d k m : Octets) (pt : AffPt Fp) (u : StateSnap) : Prop :=
  ∃ a : GeVal, GeCanonical a ∧ a.toAffPt = pt ∧ At76 s v d k m a u

theorem from51 (mach : Machine E base sc b fe) (acc : AttemptAccess E s v)
    (hx : At51 s v d k m a t) :
    Contract E (pcAt base 51) (pcAt base 76) (atSnap s t) (holds s (At76 s v d k m a)) := by
  obtain ⟨y,run,hy⟩ := sumStage mach.code mach.arith mach.add acc hx
  refine Contract.seq (run.seq (signStage mach.code mach.arith acc hy)) (fromHolds ?_)
  intro z hz
  refine Contract.seq (checkS mach.code mach.tests hz) (fromHolds ?_)
  intro l hl
  exact lowStage mach.code mach.neg mach.select acc hl

theorem withPoint (mach : Machine E base sc b fe) (acc : AttemptAccess E s v)
    (ctx : Context s v d k m t) (ar : Affine s t.V (t.sp + 32#64) a)
    (rd : Reads s t.V (t.sp + 264#64) (scFromBytes (encoded a.x)).1)
    (ov : t.g[0] = (scFromBytes (encoded a.x)).2) :
    Contract E (pcAt base 42) (pcAt base 76) (atSnap s t) (holds s (At76 s v d k m a)) := by
  refine Contract.seq (checkR mach.code mach.tests acc ctx ar rd ov) (fromHolds ?_)
  exact fun _ hx => from51 mach acc hx

theorem arithmetic (mach : Machine E base sc b fe) (acc : AttemptAccess E s v)
    {pt : AffPt Fp} (h : At42 s v d k m pt t) :
    Contract E (pcAt base 42) (pcAt base 76) (atSnap s t) (holds s (Signed s v d k m pt)) := by
  apply h.point.elim
  intro a ha
  have rest := withPoint mach acc h.toContext ha.1 ha.2.2.2.1 ha.2.2.2.2
  refine Contract.conseq (fun _ h => h) rest ?_
  rintro w ⟨u,hu,hw⟩
  exact ⟨u,⟨a,ha.2.1,ha.2.2.1,hu⟩,hw⟩

theorem throughLow {c : Call} {nonce : Bytes 32}
    (mach : Machine E base sc b fe) (curve : Curve α)
    (access : AttemptAccess E c.s₀ v) (args : AttemptArgs c nonce v)
    (table : TableView c.s₀ v (tableAddress b)) :
    Contract E (pcAt base 0) (pcAt base 76) (atSnap c.s₀ v)
      (holds c.s₀ (Signed c.s₀ v (input c.a.sk) (input nonce) (input c.a.msg)
        (curve.embed (smul curve.law (scFromBytes (input nonce)).1.val curve.G)))) := by
  refine Contract.seq (throughPoint mach curve access args table) (fromHolds ?_)
  exact fun _ h => arithmetic mach access h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
