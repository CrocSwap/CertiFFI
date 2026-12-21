/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptCarry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Multiply, add the message, invert the nonce in place and form the signature scalar before low-S selection. -/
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

open Scalar.CtScInv (inverse)

def numerator (d m : Octets) (a : GeVal) :=
  scAdd (scMul (scFromBytes (encoded a.x)).1 (scFromBytes d).1) (scFromBytes m).1

def rawS (d k m : Octets) (a : GeVal) :=
  scMul (inverse (scFromBytes k).1) (numerator d m a)

structure At58 (s : State) (v : StateSnap) (d k m : Octets) (a : GeVal) (t : StateSnap) : Prop
    extends Carry s v d k a t where
  one : t.g[21] = 1#64
  dst : t.g[0] = t.sp + 296#64
  src : t.g[1] = t.sp + 296#64
  nonce : Reads s t.V (t.sp + 296#64) (scFromBytes k).1
  sum : Reads s t.V (t.sp + 200#64) (numerator d m a)

structure At63 (s : State) (v : StateSnap) (d k m : Octets) (a : GeVal) (t : StateSnap) : Prop
    extends Carry s v d k a t where
  one : t.g[21] = 1#64
  sig : Reads s t.V (t.sp + 232#64) (rawS d k m a)

theorem WrittenAt {x : Limbs4} (e : Written s t i x u) :
    Reads s u.V (u.sp + BitVec.ofNat 64 i) x := by rw [e.sp]; exact e.result

theorem oneAfter (e : Effect t i n u) (h : t.g[21] = 1#64) : u.g[21] = 1#64 :=
  (e.regs 21 (by decide) (by decide)).trans h

theorem boundOfCanonical {x : Limbs4} (cx : ScLimbs.Canonical x) : x.val < scN := by
  rw [← ScLimbs.toNat_eq_val]; exact cx

theorem sumStage (im : Code E base) (ar : Arithmetic E base sc) (plus : Addition E base sc)
    (acc : AttemptAccess E s v) (h : At51 s v d k m a t) :
    ∃ u, Contract E (pcAt base 51) (pcAt base 58) (atSnap s t) (atSnap s u) ∧
      At58 s v d k m a u := by
  obtain ⟨x,r1,e1⟩ := multiply im ar acc h.frame.toLive 51 (by decide) 25 264 360
    (by decide) (by decide) (by decide) h.dst h.src h.rhs h.r h.key
  have cx := h.toCarry.after e1.toEffect (by decide) (by decide) (by decide)
  obtain ⟨y,r2,e2,p2,q2,b2⟩ := setup52 im cx.frame
  have cy := cx.setup e2 (by decide)
  have product := e2.toStep.read _ (WrittenAt e1)
  have msg := e2.toStep.read _ (e1.toEffect.move 328 (by decide) (by decide) h.msg)
  obtain ⟨z,r3,e3⟩ := addCall im plus acc cy.frame.toLive p2 q2 b2 product msg
    (boundOfCanonical (scMul_spec (scFromBytes (encoded a.x)).1 (scFromBytes d).1).2)
    (boundOfCanonical (scFromBytes_spec m).2.1)
  have cz := cy.after e3.toEffect (by decide) (by decide) (by decide)
  obtain ⟨u,r4,e4,p4,q4⟩ := setup56 im cz.frame
  have nx := e1.toEffect.move 296 (by decide) (by decide) h.nonce
  have nz := e3.toEffect.move 296 (by decide) (by decide) (e2.toStep.read _ nx)
  exact ⟨u,((r1.seq r2).seq r3).seq r4,cz.setup e4 (by decide),
    oneAfter e4.effect (oneAfter e3.toEffect (oneAfter e2.effect (oneAfter e1.toEffect h.one))),
    p4,q4,e4.toStep.read _ nz,e4.toStep.read _ (WrittenAt e3)⟩

theorem signStage (im : Code E base) (ar : Arithmetic E base sc)
    (acc : AttemptAccess E s v) (h : At58 s v d k m a t) :
    Contract E (pcAt base 58) (pcAt base 63) (atSnap s t) (holds s (At63 s v d k m a)) := by
  refine Contract.seq (invert im ar acc h.frame.toLive h.dst h.src h.nonce) (fromHolds ?_)
  intro x ex
  have cx := h.toCarry.after ex.toEffect (by decide) (by decide) (by decide)
  obtain ⟨y,r1,e1,p1,q1,b1⟩ := setup59 im cx.frame
  have cy := cx.setup e1 (by decide)
  have sum := e1.toStep.read _ (ex.toEffect.move 200 (by decide) (by decide) h.sum)
  obtain ⟨z,r2,e2⟩ := multiply im ar acc cy.frame.toLive 62 (by decide) 29 296 200
    (by decide) (by decide) (by decide) p1 q1 b1 (e1.toStep.read _ (WrittenAt ex)) sum
  exact establish (t := z) (r1.seq r2) ⟨cy.after e2.toEffect (by decide) (by decide) (by decide),
    oneAfter e2.toEffect (oneAfter e1.effect (oneAfter ex.toEffect h.one)),WrittenAt e2⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
