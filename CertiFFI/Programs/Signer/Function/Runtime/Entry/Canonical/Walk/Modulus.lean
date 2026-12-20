/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Payload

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

abbrev object (r : LaunchRecord) := Seal.addr r Facts.dataSlot.value

theorem objectMem : (object r,40) ∈ a.words r e.pa := by simp [object,IscRt.words]

theorem objectLow (w : Warm a r e s) : (object r).toNat + 40 ≤ 2^55 :=
  w.bound (object r,40) (by simp [objectMem])

theorem modRead {C : Context} {n j : Nat} {v : VA}
    (w : Warm a r e s) (run : C.Run (reserve a e) n s z) (hj : j ≤ 32)
    (mem : BytesAt (userMem s) (object r + BitVec.ofNat 64 j) v) :
    BytesAt (userMem z) (object r + BitVec.ofNat 64 j) v := by
  intro i hi
  refine Eq.trans ?_ (mem i hi)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact run.frame _ (lowBit (lowAdd (objectLow w) _ (by omega)))
    (keepByte w ⟨(object r,40),List.mem_append_left _ objectMem,j + i,by change _ < 40;omega,rfl⟩)

theorem modulus {C : Context} {n : Nat} (image : ImageAt r s) (w : Warm a r e s)
    (run : C.Run (reserve a e) n s z) : Four z (object r)
    scalarModulus.w0.toBitVec scalarModulus.w1.toBitVec
    scalarModulus.w2.toBitVec scalarModulus.w3.toBitVec := by
  obtain ⟨x,y,p,q⟩ := modulusData image
  exact four (modRead w run (by decide) x) (modRead w run (by decide) y)
    (modRead w run (by decide) p) (modRead w run (by decide) q)

theorem operandLeaves {C : Context} {n : Nat} {b : VA}
    (w : Warm a r e s) (run : C.Run (reserve a e) n s z)
    (mem : (b,40) ∈ a.stores e.sp0 ++ a.words r e.pa) (i : Nat) (hi : i < 32) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset z) (b + 8 + BitVec.ofNat 64 i) := by
  apply run.walk (fun x => IsaWitness.Release.Export.ReadReadyView.NormalLeaf x _)
    (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h)
  have h := w.normal _ mem (8 + i) (by change _ < 40;omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
  exact h

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
