/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ToCompare
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.SegB.Readback
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindData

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

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push (le_app_lo le_app_hi)

def Four (s : State) (p l0 l1 l2 l3 : VA) : Prop :=
  ∀ i < 4, read64 (abiView (userSide s)) (addr p (8 + 8 * i)) = some ([l0,l1,l2,l3].getD i 0)

theorem readWord {b v : VA} (data : BytesAt (userMem s) b v) :
    read64 (abiView (userSide s)) b = some v := by
  have h := SegB.readLimb (abiView (userSide s)) b v data
  simp only [read64,h,Option.map_some,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem four {p l0 l1 l2 l3 : VA}
    (h0 : BytesAt (userMem s) (p + 8#64) l0) (h1 : BytesAt (userMem s) (p + 16#64) l1)
    (h2 : BytesAt (userMem s) (p + 24#64) l2) (h3 : BytesAt (userMem s) (p + 32#64) l3) :
    Four s p l0 l1 l2 l3 := by
  intro i hi
  match i with
  | 0 => exact readWord h0
  | 1 => exact readWord h1
  | 2 => exact readWord h2
  | 3 => exact readWord h3
  | _+4 => omega

theorem unpack {p l h : VA} {n : Nat}
    (low : p.toNat + 40 ≤ 2^55) (hn : n ≤ 24)
    {V : VA → Option (BitVec 8)} (view : View z V)
    (bytes : BytesAt V (addr p n) (h ++ l)) :
    BytesAt (userMem z) (addr p n) l ∧ BytesAt (userMem z) (addr p (n+8)) h := by
  have pair : BytesAt (userMem z) (addr p n) (h ++ l) := by
    intro j hj
    have bound : (addr p n).toNat + 16 ≤ 2^55 := by
      rw [addr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
    have v := view _ (lowAdd bound j hj)
    rw [el0ReadByte_seeReset] at v
    exact v.trans (bytes j hj)
  constructor
  · intro j hj
    rw [pair j (by omega),le_app_lo _ _ _ hj]
  · intro j hj
    have eq : addr p (n+8) + BitVec.ofNat 64 j = addr p n + BitVec.ofNat 64 (8+j) := by
      simp only [addr,BitVec.ofNat_add,BitVec.add_assoc]
    rw [eq,pair (8+j) (by omega),le_app_hi _ _ _ hj]

theorem payload {d : SegB.Ent} (view : View z (d.viewAt 9)) (low : d.blk.toNat + 40 ≤ 2^55) :
    Four z d.blk d.g0[20] d.g0[21] d.g0[22] d.g0[23] := by
  have lo := unpack (n := 8) (l := d.g0[20]) (h := d.g0[21]) low (by decide) view (SegB.firstPair d)
  have hi := unpack (n := 24) (l := d.g0[22]) (h := d.g0[23]) low (by decide) view (SegB.secondPair d)
  exact four lo.1 lo.2 hi.1 hi.2

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
