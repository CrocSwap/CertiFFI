/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResume
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow

/-! Isolate the three positions of TrustBodyRun with a synthetic record.
No assertion about Sail reachability or deployment execution. -/
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History.BodyChecks
open OSWitness.Contract OSWitness.Standard OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS sealLR el pc)
open IsaWitness.Std (State)
set_option autoImplicit false
noncomputable section

private def one (p t : State) : List RunStep := [⟨0, false, .cycle, p, t⟩]

private def off := (sealLR - 0x80#64).toNat

private theorem marker : Sealed 0x80#64 off (userSide stS) :=
  sealed_stS off (by decide +kernel)

private def body (p t : State) :=
  TrustBodyRun 0 0 (fun _ _ _ => .allow) id 0 FW 0x80#64 0x80#64 imgW off
    stS (one p t) [kW 0, kW 0]

private theorem first (p t : State) : InWindowS 0 stS (one p t) 0 0#64 1 := by
  refine ⟨by decide, ?_⟩
  intro i s _ hi hs
  have : i = 0 := by omega
  subst i
  cases hs
  exact fun ret => absurd (pc.symm.trans ret.2) (by decide)

private theorem only {i : Nat} {s : State} (h : sufPrev 0 stS (one stS stS) i = some s) :
    s = stS := by
  match i with
  | 0 | 1 => cases h; rfl
  | _ + 2 => contradiction

private theorem positive : body stS stS := by
  intro i0 e _ _ _ _ _ _ _ _ pa pb _ prev _ entry _
  cases only prev
  cases entry.x0.symm.trans cardEntryU_stS.x0
  cases entry.x1.symm.trans cardEntryU_stS.x1
  refine ⟨?_, ?_, ?_⟩
  · intro k h
    have same : k = kW 0 := by
      rcases h with ⟨_, hk⟩ | ⟨j, u, hj, _, _, _, hk⟩
      · cases hk; rfl
      · cases j with
        | zero => cases hk; rfl
        | succ => contradiction
    subst k
    exact ⟨linuxQuiet_kW 0, rseqIso_kW 0⟩
  · intro i s _ h _
    cases only h
    exact ⟨cardEntryS_stS, residentX_stS⟩
  · intro i k a l b _ _ ends _
    rcases ends with ⟨_, hk, rfl, j, u, _, hj, _, hl, rfl⟩ |
      ⟨m, j, u, v, env, hm, _, hj, _⟩
    · cases j with
      | zero =>
        cases hj
        cases hk
        cases hl
        exact ⟨cardEntryS_stS, residentX_stS, viewKept_refl _ _ _ _⟩
      | succ => contradiction
    · cases j with
      | zero => have := env.1; omega
      | succ => contradiction

/-- A pending next type at the input fails B3. The same change at the
terminal output fails B2 even though there is no subsequent own step. -/
example : body stS stS ∧ ∃ bad, linuxResumeInv bad (kW 0) 0 ∧ userSide bad = userSide stS ∧
    ¬ body bad stS ∧ ¬ body stS bad := by
  obtain ⟨bad, inv, same, pending, _⟩ := EntryTransfer.pending_resume 0
  have fail (base pa pb) (h : CardEntryS base pa pb bad) : False := by
    have eq := h.btypeNext
    rw [pending] at eq
    cases eq
  refine ⟨positive, bad, inv, same, ?_, ?_⟩
  · intro h
    have step := (h 0 stS _ _ _ _ _ _ _ _ _ _ _ rfl el cardEntryU_stS marker).2.2
    have ends : SegEnds 0 stS (one bad stS) [kW 0, kW 0] 0 (kW 0) stS (kW 0) bad :=
      .inl ⟨rfl, rfl, rfl, 0, ⟨0, false, .cycle, bad, stS⟩,
        ⟨by decide, by intros; omega⟩, rfl, rfl, rfl, rfl⟩
    exact fail _ _ _ (step 0 _ _ _ _ (by decide) (first _ _) ends inv.1.1).1
  · intro h
    have current := (h 0 stS _ _ _ _ _ _ _ _ _ _ _ rfl el cardEntryU_stS marker).2.1
    exact fail _ _ _ (current 1 bad (first _ _) rfl inv.1.1).1

end
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History.BodyChecks
