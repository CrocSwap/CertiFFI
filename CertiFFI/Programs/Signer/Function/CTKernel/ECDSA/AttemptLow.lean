/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptSign
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Test the signature scalar and select its low representative. -/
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

def highBit (x : Limbs4) := if x.val > scH then 1#64 else 0#64
def lowValue (x : Limbs4) := scCmov x (scNeg x) (highBit x)

structure At68 (s : State) (v : StateSnap) (d k m : Octets) (a : GeVal) (t : StateSnap) : Prop
    extends Carry s v d k a t where
  bit : t.g[0] = highBit (rawS d k m a)
  nz : t.g[28] = nonzero (rawS d k m a)
  sig : Reads s t.V (t.sp + 232#64) (rawS d k m a)

structure At76 (s : State) (v : StateSnap) (d k m : Octets) (a : GeVal) (t : StateSnap) : Prop
    extends Carry s v d k a t where
  bit : t.g[21] = highBit (rawS d k m a)
  nz : t.g[28] = nonzero (rawS d k m a)
  sig : Reads s t.V (t.sp + 232#64) (lowValue (rawS d k m a))

theorem checkS (im : Code E base) (sites : Tests E base sc) (h : At63 s v d k m a t) :
    Contract E (pcAt base 63) (pcAt base 68) (atSnap s t) (holds s (At68 s v d k m a)) := by
  obtain ⟨x,r1,e1,p1⟩ := setup63 im h.frame
  have cx := h.toCarry.setup e1 (by decide)
  have sx := e1.toStep.read _ h.sig
  have zr := zeroCall im sites 64 (by decide) (s := s) (t := x) (x := rawS d k m a)
    (by rw [p1]; exact sx)
  refine Contract.seq (r1.seq zr) (fromHolds ?_)
  intro y hy
  have ey := tested hy
  have cy := cx.after ey (by decide) (by decide) (by decide)
  obtain ⟨z,r2,e2,p2,nz⟩ := setup65 im cy.frame
  have cz := cy.setup e2 (by decide)
  have sz := e2.toStep.read _ ((testStep hy).read _ sx)
  have high := highCall im sites (s := s) (t := z) (x := rawS d k m a) (by rw [p2]; exact sz)
  have one := oneAfter ey (oneAfter e1.effect h.one)
  rw [one,hy.value] at nz
  refine Contract.conseq (fun _ a => a) (r2.seq high) ?_
  rintro w ⟨u,hu,hw⟩
  exact ⟨u,⟨cz.after (tested hu) (by decide) (by decide) (by decide),hu.value,
    (hu.regs 28 (by decide) (by decide)).trans nz,(testStep hu).read _ sz⟩,hw⟩

theorem lowStage (im : Code E base) (neg : Negation E base sc) (sel : Selection E base sc)
    (acc : AttemptAccess E s v) (h : At68 s v d k m a t) :
    Contract E (pcAt base 68) (pcAt base 76) (atSnap s t) (holds s (At76 s v d k m a)) := by
  obtain ⟨x,r1,e1,p1,q1,b1⟩ := setup68 im h.frame
  have cx := h.toCarry.setup e1 (by decide)
  have sx := e1.toStep.read _ h.sig
  have ca : (rawS d k m a).val < scN := boundOfCanonical
    (scMul_spec (Scalar.CtScInv.inverse (scFromBytes k).1) (numerator d m a)).2
  have run := negateCall im neg (cx.frame.toLive.stack acc) p1 q1 sx ca
  refine Contract.seq (r1.seq run) (fromHolds ?_)
  intro y hy
  have cy := cx.after hy.toEffect (by decide) (by decide) (by decide)
  obtain ⟨z,r2,e2,p2,q2,b2⟩ := setup72 im cy.frame
  have cz := cy.setup e2 (by decide)
  have sz := e2.toStep.read _ (hy.toEffect.move 232 (by decide) (by decide) sx)
  obtain ⟨u,r3,e3⟩ := selectCall im sel (cz.frame.toLive.stack acc) p2 q2 sz
    (e2.toStep.read _ (WrittenAt hy))
  have by21 : y.g[21] = highBit (rawS d k m a) :=
    (hy.regs 21 (by decide) (by decide)).trans (b1.trans h.bit)
  have by28 : y.g[28] = nonzero (rawS d k m a) :=
    (hy.regs 28 (by decide) (by decide)).trans
      ((e1.regs 28 (by decide) (by decide) (by decide) (by decide)).trans h.nz)
  refine establish (t := u) (r2.seq r3)
    ⟨cz.after e3.toEffect (by decide) (by decide) (by decide),?_,?_,?_⟩
  · exact (e3.regs 21 (by decide) (by decide)).trans
      ((e2.effect.regs 21 (by decide) (by decide)).trans by21)
  · exact (e3.regs 28 (by decide) (by decide)).trans
      ((e2.effect.regs 28 (by decide) (by decide)).trans by28)
  · have rd := WrittenAt e3
    rw [b2,by21] at rd
    exact rd

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
