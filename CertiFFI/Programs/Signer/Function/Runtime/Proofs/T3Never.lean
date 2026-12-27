/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Never
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPos

open OSWitness.Deploy.MemLink (sealPos)
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.OS.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open IsaWitness.Std.UserView.Abi
private theorem firstMissing {v : View} {p : BitVec 64} (h : v.mem p = none) :
    read64 v p = none := by
  unfold read64
  simp only [IsaWitness.Std.UserView.Abi.readLE, h]
  rfl

private theorem guard {u : UserSide} {lb : BitVec 64} {off : Nat}
    (h : (CertiFFI.Card.OS.Standard.abiView u).gpr 29 = 0#64)
    (h0 : (CertiFFI.Card.OS.Standard.abiView u).mem 0#64 = none) (h8 : (CertiFFI.Card.OS.Standard.abiView u).mem 8#64 = none) :
    ¬ Sealed lb off u := by
  rintro ⟨fps, head, next, fp, last, lr⟩
  rw [h] at head
  cases fps with
  | nil => cases head
  | cons a tail =>
    have ha : a = 0#64 := Option.some.inj head
    subst a
    cases tail with
    | nil =>
      have he : (0#64 : BitVec 64) = fp := Option.some.inj last
      subst fp
      have hm : read64 (CertiFFI.Card.OS.Standard.abiView u) (addr 0#64 8) = none := firstMissing h8
      rw [hm] at lr
      cases lr
    | cons b rest =>
      have hn := next 0 0#64 b rfl rfl
      rw [firstMissing h0] at hn
      cases hn

variable {r : LaunchRecord} {path : List UInt8} {fp : State → List Buffer}
  {s : State} {k : LinuxK} {ys : List State} {cs : List CycleObs} {x : RealRun}
  {out : List (BitVec 8) × List (BitVec 8)}

theorem Launch.pin (h : Launch r path fp x k ys s) (ks : List LinuxK) :
    LaunchPin r.vvar r.vdso r.fa r.main (r.base + BitVec.ofNat 64 Facts.entryOff)
      (ImageAtLaunch r) x k ys ks := by
  intro t ht _
  have he := Option.some.inj (ht.symm.trans h.1)
  exact he.symm ▸ h.2.2.1

theorem runN_single (main : Nat) : SingleThread main (runN main s ys out) := by
  intro t h
  simp [runN, h]

theorem runN_initial (main : Nat) : prevState (runN main s ys out) main ys 0 = some s := by
  simp [prevState, runN]

theorem insertN_obs (P : CycleProj) (i : Nat) :
    (insertN P x cs).obs x i = cs[i]? := by simp [insertN]

theorem insertN_ne (P : CycleProj) {y : RealRun} (hne : y ≠ x) (i : Nat) :
    (insertN P x cs).obs y i = P.obs y i := by simp [insertN, hne]

theorem Miss.none (h : Miss r s ys cs) (P : CycleProj) (x : RealRun) :
    sealPos (insertN P x cs) (r.base + BitVec.ofNat 64 Facts.postSealRootOff) x = none := by
  obtain ⟨_, _, _, _, _, miss, _, _⟩ := h
  apply sealPos_eq_none_iff.mpr
  intro i c hc
  rw [insertN_obs] at hc
  exact miss c (List.mem_of_getElem? hc)

theorem Miss.guard (h : Miss r s ys cs) (i : Nat) (t : State)
    (ht : prevState (runN r.main s ys out) r.main ((runN r.main s ys out).states r.main) i =
      some t) : ¬ Sealed r.base Facts.sealOff (userSide t) := by
  have hm : t ∈ s :: ys := by
    cases i with
    | zero =>
      simp [prevState, runN] at ht
      exact List.mem_cons.mpr (.inl ht.symm)
    | succ j =>
      simp only [prevState, runN, ↓reduceIte] at ht
      exact List.mem_cons.mpr (.inr (List.mem_of_getElem? ht))
  obtain ⟨_, _, _, _, _, _, _, bare⟩ := h
  obtain ⟨a,b,c⟩ := bare t hm
  exact T3.guard a b c

end CertiFFI.Programs.Signer.Runtime.T3
