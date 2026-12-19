/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
public import CertiFFI.Programs.Signer.Function.Card.TrustVG
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractC4Proofs

Contract phase C4: `admissible_of_behaviour` (the card window is admissible at every card entry,
from b5, b-in and the footprint) and claim 2, `trustVLNC_of_contract` (the contract with the
program's facts and behaviour gives the non-call `TrustVLNC` at the program's card). The guard
transfer is D2158's direction: `PredW`-good chains are `PredT`-good (C2 repack), so the
`PredT` guard implies the `PredW` guard.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractRepack
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Contract
open OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy

/-- **C4.** `Admissible` of the card window at every card entry. -/
theorem admissible_of_behaviour : admissible_of_behaviour_claim := by
  intro vvar vdso fa real _ D tidOf main L b P F hF hB x ys ks i0 s0 k hE
  obtain ⟨hex, hrd, hwr, hrs, hst, hlz, hrg, hcs⟩ := hB.inputsAdmissible x ys ks i0 s0 k hE
  exact ⟨hB.sealedAtEntries x ys ks i0 s0 k hE, hex, fun va h => (hrd va h).1, hwr,
    fun va h => (hrd va h).2, hF.low, hF.noVvar, hrs, hst, hlz, hrg, hcs⟩

private theorem ks_of_prev {O : OSContract} {real : Type} [SailReal real]
    {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun} {k0 : O.K}
    {ys : List State} {ks : List O.K} {i : Nat} {s : State}
    (hV : LessThanBit.SeqViewV1Data O real D tidOf main x k0 ys ks) (h : prevState x main ys i = some s) :
    ∃ k, ks[i]? = some k := by
  obtain ⟨-, -, hlen, h0, -, -⟩ := hV
  cases i with
  | zero => exact ⟨k0, h0⟩
  | succ j =>
    change ys[j]? = some s at h
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨ks[j + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩

private theorem rangeOK_congr {Rd Rx Rw Rd' Rx' Rw' : VA → Prop} {s : State} (h1 : Rd = Rd')
    (h2 : Rx = Rx') (h3 : Rw = Rw') (h : RangeOK Rd Rx Rw s) : RangeOK Rd' Rx' Rw' s := by
  subst h1 h2 h3; exact h

/-- **Claim 2.** `Contract` ∧ the program's facts and behaviour → `TrustVLNC` at its card. -/
theorem trustVLNC_of_contract : trustVLNC_of_contract_claim := by
  intro vvar vdso fa real _ D tidOf main L b P F hOk _ hF hB hC x hx
  obtain ⟨k0, ys, ks, hV, hPin, hW⟩ := hC x hx
  refine ⟨k0, ys, ks, hV, hPin, ?_⟩
  intro i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hel hU hSeal
  obtain ⟨k, hk⟩ := ks_of_prev hV hs0
  have hE : CardEntryAt vvar vdso fa real D tidOf main b P F x ys ks i0 s0 k :=
    ⟨hx, ⟨k0, hV⟩, hs0, hel, hk, ⟨a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret, hU, hSeal⟩⟩
  obtain ⟨hQ, hWin, hOwn⟩ := hW (cardWin b P F) i0 s0 k hs0 hel hk hE.2.2.2.2.2
    (admissible_of_behaviour vvar vdso fa real D tidOf main L b P F hF hB x ys ks i0 s0 k hE)
  have hlen : P.card.len = 140 := by
    rw [← hOk.2.2.2.2.1]
    exact (congrArg List.length hU.codeIs).trans codeBytes_length
  obtain ⟨hRd, hRx, hRw⟩ := cardWin_sets b P F (userSide s0) hlen
  have hRd' : (cardWin b P F).Rd (userSide s0) = cardRd pa pb := by
    rw [hRd, hU.x0, hU.x1]
  have hret : (cardWin b P F).ret (userSide s0) = ret := hU.x30
  have hrep : ∀ p, SysCfgR p → SysCfgM p →
      RangeOK ((cardWin b P F).Rd (userSide s0)) ((cardWin b P F).Rx (userSide s0))
        ((cardWin b P F).Rw (userSide s0)) p →
      CardEntryS (b + BitVec.ofNat 64 P.card.entry) pa pb p ∧
        ResidentX (b + BitVec.ofNat 64 P.card.entry) pa pb p :=
    fun p hR hM hO => cardEntryS_of_contract _ _ _ p hR hM (rangeOK_congr hRd' hRx hRw hO)
  have hmono : ∀ i, NoCallSince (OSWitness.Linux.linuxOS vvar vdso fa) real D (tidOf main)
      (PredT (OSWitness.Linux.linuxOS vvar vdso fa) F (b + BitVec.ofNat 64 P.card.entry) pa pb)
      x main ys ks i0 i →
      NoCallSince (OSWitness.Linux.linuxOS vvar vdso fa) real D (tidOf main)
        (PredW (OSWitness.Linux.linuxOS vvar vdso fa) (cardWin b P F) (userSide s0))
        x main ys ks i0 i := by
    intro i h j s s' k1 k1' a1' a2' a3' a4' a5' a6' hst
    obtain ⟨kp, p, t, hc, hP, hrest⟩ := hst
    refine h j s s' k1 k1' a1' a2' a3' a4' a5' a6' ⟨kp, p, t, hc, fun hel => ?_, hrest⟩
    obtain ⟨hR, hM, hO, hVk⟩ := hP hel
    exact ⟨(hrep p hR hM hO).1, (hrep p hR hM hO).2, hVk⟩
  refine ⟨fun k' hk' => ?_, fun i s hiw hs hel' hnc => ?_,
    fun i s s' k1 k1' hi hiw hs hy hk1 hk1' hnc => ?_⟩
  · obtain rfl := Option.some.inj (hk.symm.trans hk')
    exact hQ k hk
  · rw [← hret] at hiw
    obtain ⟨hR, hM⟩ := hWin i s hiw hs hel'
    obtain ⟨hM', hO⟩ := hM (hmono i hnc)
    exact hrep s hR hM' hO
  · rw [← hret] at hiw
    refine CertiFFI.Programs.Signer.Function.Card.TrustVG.ownStepW_mono ?_
      (hOwn i s s' k1 k1' hi hiw hs hy hk1 hk1')
    intro k2 s2 kp p h hel
    obtain ⟨hR, hM, hVk⟩ := h hel
    obtain ⟨hM', hO⟩ := hM (hmono i hnc)
    exact ⟨(hrep p hR hM' hO).1, (hrep p hR hM' hO).2, hVk⟩

end CertiFFI.Programs.Signer.Function.Card.ContractRepack
