/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Restores

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

open CertiFFI.Programs.Signer.Spec.Secp256k1

def decision (m : Main.Ent) : VA :=
  flow m.p0 m.p1 m.p2 m.p3 scalarModulus.w0.toBitVec scalarModulus.w1.toBitVec
    scalarModulus.w2.toBitVec scalarModulus.w3.toBitVec

theorem decisionBit (m : Main.Ent) : decision m = 0#64 ∨ decision m = 1#64 := by
  have high (x : VA) : x >>> 63 = 0#64 ∨ x >>> 63 = 1#64 := by
    have le : (x >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have := x.isLt
      omega
    by_cases z : (x >>> 63).toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq z)
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat];omega))
  unfold decision flow
  exact high _

theorem Freed.saved (h : Freed xi a u t z y f v) :
    (tailArgs r e s v).g0[20] = decision (mainArgs r e s) :=
  (h.post.2.1.abi.1 20 (by decide) (by decide)).trans (h.entry.saved.trans h.cmp.post.2.1.1)

theorem Freed.result (h : Freed xi a u t z y f v)
    (pass : passes (args e.a r.base s) = true) :
    ((tailArgs r e s v).gAt 7)[0].setWidth 8 = iscRes e.a := by
  have hi : Scalar.limbOr e.a.l0.toBitVec e.a.l1.toBitVec e.a.l2.toBitVec e.a.l3.toBitVec
      e.a.l4.toBitVec e.a.l5.toBitVec e.a.l6.toBitVec e.a.l7.toBitVec &&& 0xffffffff00000000#64 = 0#64 :=
    beq_iff_eq.mp pass
  have val := Scalar.isCanonicalFlow_eq e.a
  unfold Scalar.isCanonicalFlow at val
  simp only [hi, ne_eq, not_true_eq_false, ite_false] at val
  have eq : (tailArgs r e s v).result = if e.a.isCanonical then 1#64 else 0#64 := by
    unfold Tail.Ent.result
    rw [h.saved];exact val
  simp [Tail.Ent.gAt,Tail.Ent.stepG,eq,iscRes]
  split <;> rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
