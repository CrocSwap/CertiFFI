/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixViewAt

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open Sail IsaWitness.Std OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy

variable {x : RealRun} {main : Nat} {ys zs : List State} {s0 : State}

private theorem prev_left {i : Nat} (h : i ≤ ys.length) :
    prevState x main (ys ++ zs) i = prevState x main ys i := by
  cases i with
  | zero => rfl
  | succ i => exact List.getElem?_append_left (by omega)

private theorem at_right {α : Type} (a b : List α) (i : Nat) :
    (a ++ b)[a.length + i]? = b[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem prev_right (h : prevState x main ys ys.length = some s0) (zs : List State)
    (i : Nat) : prevState x main (ys ++ zs) (ys.length + i) = (s0 :: zs)[i]? := by
  cases i with
  | zero => exact (prev_left (Nat.le_refl _)).trans h
  | succ i => exact at_right ys zs i

private theorem agree_suffix {α : Type} {p q r : List α}
    (hp : p = r.take p.length) (hq : q <:+ r) (hl : p.length + q.length = r.length) :
    p ++ q = r := by
  obtain ⟨t, rfl⟩ := hq
  rw [List.length_append] at hl
  rw [Nat.add_right_cancel hl, List.take_left] at hp
  rw [hp]

/-- Join the prefix and M5's suffix at their shared record. Retain the exact suffix
record and environment indices on this same whole view for C2. -/
theorem splice_at_seal {O : OSContract} {real : Type} [SailReal real]
    {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {k0 kS : O.K}
    {seq : List RunStep} {kp ks vs : List O.K}
    (hp : PrefixView O real D tidOf main x s0 k0 ys kp)
    (hk : kp.getLast? = some kS)
    (hl : ys.length + (threadStates seq main).length = (x.states main).length)
    (hv : SuffixViewAt O real D tidOf main x s0 kS seq ks vs) :
    ∃ ws : List O.K,
      SeqViewV1Data O real D tidOf main x k0 (ys ++ threadStates seq main) ws ∧
      (∀ i k, ws[ys.length + i]? = some k → SegStart main seq ks i k) ∧
      (∀ i a b ka kb, prevState x main (ys ++ threadStates seq main) (ys.length + i) = some a →
        (ys ++ threadStates seq main)[ys.length + i]? = some b →
        ws[ys.length + i]? = some ka → ws[ys.length + i + 1]? = some kb →
        OwnStepP O real D (SegEnds main s0 seq ks i) (tidOf main) ka a kb b) := by
  obtain ⟨hlaunch, hys, hkp, hk0, hpre, hj⟩ := hp
  obtain ⟨hsuf, hks, hvs, hzero, hat, hown, kl, sl, kf, p, hkl, hsl, hc, ho⟩ := hv
  let ws := kp.take ys.length ++ vs
  have ht : (kp.take ys.length).length = ys.length := by
    rw [List.length_take, hkp, Nat.min_eq_left (by omega)]
  have hr (i : Nat) : ws[ys.length + i]? = vs[i]? := by
    simpa only [ht] using at_right (kp.take ys.length) vs i
  have hleft (i : Nat) (hi : i ≤ ys.length) : ws[i]? = kp[i]? := by
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rw [List.getLast?_eq_getElem?, hkp, Nat.add_sub_cancel] at hk
      exact (hr 0).trans (hzero.trans hk.symm)
    · unfold ws
      rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left h]
  have step (i : Nat) (a b : State) (ka kb : O.K)
      (ha : prevState x main (ys ++ threadStates seq main) (ys.length + i) = some a)
      (hb : (ys ++ threadStates seq main)[ys.length + i]? = some b)
      (hka : ws[ys.length + i]? = some ka) (hkb : ws[ys.length + i + 1]? = some kb) :
      OwnStepP O real D (SegEnds main s0 seq ks i) (tidOf main) ka a kb b := by
    rw [prev_right hj] at ha
    rw [at_right] at hb
    rw [hr] at hka
    rw [Nat.add_assoc, hr] at hkb
    exact hown i a b ka kb ha hb hka hkb
  refine ⟨ws, ⟨hlaunch, ?_, ?_, (hleft 0 (Nat.zero_le _)).trans hk0, ?_, ?_⟩, ?_, step⟩
  · rw [List.map_append]
    exact agree_suffix (by simpa only [List.length_map] using hys) hsuf
      (by simpa only [List.length_map] using hl)
  · simp only [ws, List.length_append, ht, hvs, Nat.add_assoc]
  · intro i a b ka kb ha hb hka hkb
    by_cases hi : i < ys.length
    · rw [prev_left (Nat.le_of_lt hi)] at ha
      rw [List.getElem?_append_left hi] at hb
      rw [hleft i (Nat.le_of_lt hi)] at hka
      rw [hleft _ hi] at hkb
      exact hpre i a b ka kb ha hb hka hkb
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      exact ownStepP_own O real D (step j a b ka kb ha hb hka hkb)
  · rw [List.length_append, hr, prev_right hj]
    exact ⟨kl, sl, kf, p, hkl, hsl, hc, ho⟩
  · intro i k hi
    rw [hr] at hi
    cases i with
    | zero => exact .inl ⟨rfl, hks.trans (hzero.symm.trans hi)⟩
    | succ i =>
      have lt := (List.getElem?_eq_some_iff.mp hi).choose
      rw [hvs] at lt
      obtain ⟨j, st, hj', hn, he, -, hi', hk'⟩ :=
        hat i _ (List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ lt))
      exact .inr ⟨j, st, hj', hn, he, congrArg Nat.succ hi', hk'.symm.trans hi⟩

open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
variable {vvar vdso : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {F : OSWitness.Machine.VA → Prop} {base lb : BitVec 64}
  {img : Image} {sealOff : Nat}

theorem prev_suf {seq : List RunStep} (h : prevState x main ys ys.length = some s0)
    (i : Nat) :
    prevState x main (ys ++ threadStates seq main) (ys.length + i) = sufPrev main s0 seq i := by
  rw [prev_right h]
  cases i <;> rfl

theorem window_suf {seq : List RunStep} {i0 i : Nat} {ret : BitVec 64}
    (h : prevState x main ys ys.length = some s0)
    (hw : InWindow x main (ys ++ threadStates seq main) (ys.length + i0) ret (ys.length + i)) :
    InWindowS main s0 seq i0 ret i := by
  refine ⟨Nat.le_of_add_le_add_left hw.1, fun j s hj hj' hs =>
    hw.2 (ys.length + j) s (Nat.add_le_add_left hj _) (Nat.add_lt_add_left hj' _) ?_⟩
  rwa [prev_suf h]

/-- The pre-seal guard places every sealed entry in the suffix, including index
zero of the suffix. The shifted window ends at exactly the same return. -/
theorem trustVBody_of_splice {k0 kS : OSWitness.Linux.LinuxK}
    {seq : List RunStep} {kp ks vs : List OSWitness.Linux.LinuxK}
    (hp : PrefixView (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys kp)
    (hk : kp.getLast? = some kS)
    (hl : ys.length + (threadStates seq main).length = (x.states main).length)
    (hg : ∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s))
    (hb : TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks)
    (hv : SuffixViewAt (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs) :
    ∃ ws : List OSWitness.Linux.LinuxK,
      SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0
        (ys ++ threadStates seq main) ws ∧
      TrustVBody vvar vdso fa real D tidOf main F base lb img sealOff x
        (ys ++ threadStates seq main) ws := by
  obtain ⟨ws, hview, hstart, hstep⟩ := splice_at_seal hp hk hl hv
  refine ⟨ws, hview, ?_⟩
  have hj := hp.2.2.2.2.2
  intro n e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret he hel hu hseal
  have hn : ys.length ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    rw [prev_left (Nat.le_of_lt lt)] at he
    exact hg n e lt he hseal
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prev_suf hj] at he
  obtain ⟨hquiet, hres, henv⟩ := hb i0 e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret he hel hu hseal
  refine ⟨fun k h => hquiet k (hstart i0 k h), ?_, ?_⟩
  · intro m s hw hs hEL
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans hn hw.1)
    rw [prev_suf hj] at hs
    exact hres i s (window_suf hj hw) hs hEL
  · intro m a b ka kb hle hw ha hpost hka hkb
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans hn hle)
    rw [Nat.add_assoc] at hw
    obtain ⟨k, p, hc, hseg, harm⟩ := hstep i a b ka kb ha hpost hka hkb
    exact ⟨k, p, hc, henv i ka a k p (Nat.le_of_add_le_add_left hle)
      (window_suf hj hw) hseg, harm⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
