/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserTree
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResume
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferHistory

public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def parked (s : State) : State :=
  { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := 2#2 } } }

private local instance : DecidableEq ArmFull.Regime := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

private local instance : DecidableEq ArmFull.TGx := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

set_option synthInstance.maxSize 512
private local instance : DecidableEq Translate.Cfg := fun a b => by
  cases a
  cases b
  apply decidable_of_iff _ (Translate.Cfg.mk.injEq ..).to_iff.symm

private theorem cfg (va : BitVec 64) :
    Translate.cfgAt (parked stS) va = Translate.cfgAt stS va := by
  cases h : va.getLsbD 55 with
  | false =>
    rw [cfgAt_sameVARange (parked stS) va 0#64 (by rw [h]; decide),
      cfgAt_sameVARange stS va 0#64 (by rw [h]; decide)]
    decide +kernel
  | true =>
    rw [cfgAt_sameVARange (parked stS) va 0x80000000000000#64 (by rw [h]; decide),
      cfgAt_sameVARange stS va 0x80000000000000#64 (by rw [h]; decide)]
    decide +kernel

private theorem parked_map (u : State) (cfg : ∀ va, Translate.cfgAt (parked u) va = Translate.cfgAt u va) : (userSide (parked u)).map = (userSide u).map ∧
    (userSide (parked u)).mem = (userSide u).mem := by
  have mm : Translate.memOf (parked u) = Translate.memOf u := rfl
  have hm : (parked u).mem = u.mem := rfl
  constructor
  · funext va
    change userMap (parked u) va = userMap u va
    simp only [userMap, readTranslation, fetchTranslation, IsaWitness.Std.UserTranslation.readTranslation,
      IsaWitness.Std.UserTranslation.fetchTranslation, Translate.el0ReadPA?, Translate.el0Write?,
      Translate.el0FetchPA?, cfg, mm]
  · funext va
    change userMem (parked u) va = userMem u va
    simp only [userMem, Translate.el0ReadByte?, cfg, mm, hm]

private def saved (tid : Nat) : LinuxK :=
  { kW tid with saved := fun _ => some (userSide stS).regs }

private def wake (tid : Nat) (s : State) : RunStep :=
  ⟨tid, false, .atomic (fun _ => False) (fun _ => False) (fun _ => False) none, parked stS, s⟩

private theorem wake_of_view (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid : Nat)
    {s : State} (inv : linuxResumeInv s (kW tid) tid) (same : userSide s = userSide stS)
    (mem : s.mem = stS.mem) :
    WakeStep (linuxOS vvar vdso fa) id (saved tid) (saved tid) (wake tid s) := by
  have clean : ∀ p, False ↔ Changed (wake tid s) p := by
    intro p
    simp only [Changed, wake, parked, mem, ne_eq, not_true_eq_false]
  refine ⟨rfl, _, _, _, rfl, (show (2#2 : BitVec 2) ≠ 0#2 by decide), (userSide stS).regs, (userSide stS).regs,
    rfl, .inl rfl, .inl ⟨?_, s, ?_, inv, rfl⟩, clean, clean, fun _ => id⟩
  · exact V1LaunchK.launchKFor_noDeliverable vvar vdso fa stS tid tid
  · change userSide s = ⟨_, (userSide (parked stS)).map, (userSide (parked stS)).mem⟩
    rw [same, (parked_map stS cfg).1, (parked_map stS cfg).2]

private theorem wake_view {O : OSContract} {real : Type} [SailReal real]
    (D : DeploymentConstraints O) {k : O.K} {st : RunStep} {x : RealRun}
    (tidOf : Nat → O.Tid) (main : st.n = 0) (step : WakeStep O tidOf k k st)
    (states : (x.states 0).map userSide = [userSide st.post]) (out : O.Output k = x.output) :
    SuffixViewAt O real D tidOf 0 x st.pre k [st] [k, k] [k, k] := by
  obtain ⟨env, _, _, _, _, above, r, r', save, regs, ret, _⟩ := step
  have one : threadStates [st] 0 = [st.post] := by simp [threadStates, main, env]
  unfold SuffixViewAt
  rw [one, states]
  refine ⟨⟨[], rfl⟩, rfl, rfl, rfl, ?_, ?_, k, st.post, k, st.post, rfl, rfl,
    .done ⟨rfl, rfl⟩, out⟩
  · intro i b pos
    cases i with
    | succ i => simp at pos
    | zero =>
      cases Option.some.inj pos
      exact ⟨0, st, rfl, main, env, rfl, rfl, rfl⟩
  · intro i a b ka kb ha hb hka hkb
    cases i with
    | succ i => simp at hb
    | zero =>
      cases Option.some.inj ha
      cases Option.some.inj hb
      cases Option.some.inj hka
      cases Option.some.inj hkb
      rw [main] at save ret
      exact ⟨k, st.pre, .done ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl,
        0, st, ⟨by decide, fun m _ h lt => by omega⟩, rfl, env, rfl, rfl⟩,
        .inr (.inr (.inr ⟨above, r, save, .inl ⟨r', regs, ret⟩⟩))⟩


open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (sealLR)

private theorem good_body (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (off : Nat) :
    TrustBodyRun vvar vdso fa id 0 FW 0x80#64 0x80#64 imgW off
      (parked stS) [wake 0 stS] [saved 0, saved 0] := by
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret pos el entry _
  have only : ∀ i s, sufPrev 0 (parked stS) [wake 0 stS] i = some s →
      s.regs.PSTATE.EL = 0#2 → i = 1 ∧ s = stS := by
    intro i s hs he
    cases i with
    | zero =>
      cases Option.some.inj hs
      exact absurd he (show (2#2 : BitVec 2) ≠ 0#2 by decide)
    | succ i =>
      change [stS][i]? = some s at hs
      cases i with
      | zero => exact ⟨rfl, (Option.some.inj hs).symm⟩
      | succ i => simp at hs
  obtain ⟨rfl, rfl⟩ := only i0 s0 pos el
  have ha : pa = 0#64 := entry.x0.symm.trans cardEntryU_stS.x0
  have hb : pb = 0#64 := entry.x1.symm.trans cardEntryU_stS.x1
  subst pa pb
  refine ⟨?_, ?_, ?_⟩
  · intro k start
    rcases start with ⟨eq, _⟩ | ⟨pr, stp, h, _, _, _, same⟩
    · cases eq
    cases pr with
    | succ n => simp at h
    | zero =>
      cases Option.some.inj same
      have q := linuxQuiet_kW 0
      exact ⟨⟨q.handled, q.single, q.rseq, q.low, q.lazy⟩, rseqIso_kW 0⟩
  · intro i s _ hs level
    obtain ⟨_, rfl⟩ := only i s hs level
    exact ⟨cardEntryS_stS, residentX_stS⟩
  · intro i ka a kb b hi _ ends _
    rcases ends with ⟨eq, _⟩ | ⟨pr, j, before, st, seg, _, _, action, _⟩
    · omega
    cases j with
    | zero => exact absurd seg.1 (by omega)
    | succ j => simp at action

private theorem bad_body (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    {s : State} (level : s.regs.PSTATE.EL = 0#2)
    (same : userSide s = userSide stS) (bad : ¬ CardEntryS 0x80#64 0#64 0#64 s) :
    ¬ TrustBodyRun vvar vdso fa id 0 FW 0x80#64 0x80#64 imgW (sealLR - 0x80#64).toNat
      (parked stS) [wake 0 s] [saved 0, saved 0] := by
  intro body
  have sealed := sealed_stS (sealLR - 0x80#64).toNat (by decide +kernel)
  have user := cardEntryU_stS
  rw [← same] at sealed user
  have current := (body 1 s _ _ _ _ _ _ _ _ _ _ _ rfl level user sealed).2.1
  exact bad (current 1 s ⟨Nat.le_refl _, fun _ _ lo hi => by omega⟩ rfl level).1

/-- A single user trace and one saved kernel record admit two one-step
suffixes. Both are Linux WakeStep with the same parked state, no memory
change and the same user-visible result. Only one admits CardEntryS.
The sealed entry at index one activates B2. No preceding block, deployment
execution, actual seal transition or ERET is asserted. -/
theorem wake_pair (real : Type) [SailReal real] {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) :
    ∃ (x : RealRun) (k : LinuxK) (a b : RunStep),
      a.pre = b.pre ∧ a.post = stS ∧ a.post.mem = b.post.mem ∧
      userSide b.post = userSide a.post ∧
      WakeStep (linuxOS vvar vdso fa) id k k a ∧ WakeStep (linuxOS vvar vdso fa) id k k b ∧
      SuffixViewAt (linuxOS vvar vdso fa) real D id 0 x a.pre k [a] [k, k] [k, k] ∧
      SuffixViewAt (linuxOS vvar vdso fa) real D id 0 x a.pre k [b] [k, k] [k, k] ∧
      CardEntryS 0x80#64 0#64 0#64 a.post ∧
      Register.BTypeNext.get (seeReset b.post).regs = 1#2 ∧
      (∀ base pa pb, ¬ CardEntryS base pa pb b.post) ∧
      TrustBodyRun vvar vdso fa id 0 FW 0x80#64 0x80#64 imgW (sealLR - 0x80#64).toNat
        a.pre [a] [k, k] ∧
      ¬ TrustBodyRun vvar vdso fa id 0 FW 0x80#64 0x80#64 imgW (sealLR - 0x80#64).toNat
        a.pre [b] [k, k] := by
  obtain ⟨s, inv, same, pending, mem, bad⟩ := pending_resume 0
  have good := wake_of_view vvar vdso fa 0 (resumeInv_stS 0) rfl rfl
  have other := wake_of_view vvar vdso fa 0 inv same mem
  let x : RealRun := ⟨stS.mem, fun n => if n = 0 then some (parked stS) else none,
    fun n => if n = 0 then [stS] else [], (linuxOS vvar vdso fa).Output (saved 0)⟩
  refine ⟨x, saved 0, wake 0 stS, wake 0 s, rfl, rfl, mem.symm, same, good, other,
    wake_view (real := real) D id rfl good rfl rfl,
    wake_view (real := real) D id rfl other ?_ rfl, cardEntryS_stS, pending, bad,
    good_body vvar vdso fa _, bad_body vvar vdso fa inv.1.1 same (bad _ _ _)⟩
  exact congrArg (fun u => [u]) same.symm

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
