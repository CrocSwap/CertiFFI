/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNCClaims
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGBehaviour
/-!
# CertiFFI.Deploy.TrustVGNCProofs (row V, family forms of contract claims 1 and 2)

`trustVGPNC_of_trustVGP`, `trustVGNC_of_contract` and `gAdmissible_of_behaviour`, each of its
claim's type. The guard transfer
is D2158's direction, as in `trustVLNC_of_contract`: by `GRepack`, `PredW`-good chains are
`PredTG`-good, so the `PredTG` guard implies the `PredW` guard.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView OSWitness.Machine
open OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

/-- **Claim 1, family form.** NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem trustVGPNC_of_trustVGP : trustVGPNC_of_trustVGP_claim := by
  intro vvar vdso fa real _ D tidOf main lb sealOff E Entry retOf F Sys L h x hx
  obtain ⟨k0, ys, ks, hV, hL, hB⟩ := h x hx
  refine ⟨k0, ys, ks, hV, hL, ?_⟩
  intro i0 s0 e hs hel hE hS
  obtain ⟨h1, h2, h3⟩ := hB i0 s0 e hs hel hE hS
  exact ⟨h1, fun i s hw hp he _ => h2 i s hw hp he,
    fun i s s' k k' hi hw hp hy hk hk' _ => h3 i s s' k k' hi hw hp hy hk hk'⟩

private theorem ks_of_prev {O : OSContract} {real : Type} [SailReal real]
    {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun} {k0 : O.K}
    {ys : List State} {ks : List O.K} {i : Nat} {s : State}
    (hV : Card.LessThanBit.SeqViewV1Data O real D tidOf main x k0 ys ks)
    (h : prevState x main ys i = some s) :
    ∃ k, ks[i]? = some k := by
  obtain ⟨-, -, hlen, h0, -, -⟩ := hV
  cases i with
  | zero => exact ⟨k0, h0⟩
  | succ j =>
    change ys[j]? = some s at h
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨ks[j + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩

/-- **Claim 2, family form (row V generic).**
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem trustVGNC_of_contract : trustVGNC_of_contract_claim := by
  intro vvar vdso fa real _ D tidOf main L Pin lb sealOff E Entry retOf Rd Rx Rw F Sys hR hA hC
    x hx
  obtain ⟨k0, ys, ks, hV, hPin, hW⟩ := hC x hx
  refine ⟨k0, ys, ks, hV, hPin, ?_⟩
  intro i0 s0 e hs0 hel hU hSeal
  obtain ⟨k, hk⟩ := ks_of_prev hV hs0
  obtain ⟨hQ, hWin, hOwn⟩ := hW (gWin lb sealOff Entry retOf Rd Rx Rw F e) i0 s0 k hs0 hel hk
    ⟨hU, hSeal⟩ (hA x ys ks i0 s0 k e ⟨hx, ⟨k0, hV⟩, hs0, hel, hk, hU, hSeal⟩)
  have hmono : ∀ i, NoCallSince (OSWitness.Linux.linuxOS vvar vdso fa) real D (tidOf main)
      (PredTG (OSWitness.Linux.linuxOS vvar vdso fa) F Sys e) x main ys ks i0 i →
      NoCallSince (OSWitness.Linux.linuxOS vvar vdso fa) real D (tidOf main)
        (PredW (OSWitness.Linux.linuxOS vvar vdso fa) (gWin lb sealOff Entry retOf Rd Rx Rw F e)
          (userSide s0)) x main ys ks i0 i := by
    intro i h j s s' k1 k1' a1 a2 a3 a4 a5 a6 hst
    obtain ⟨kp, p, t, hc, hP, hrest⟩ := hst
    refine h j s s' k1 k1' a1 a2 a3 a4 a5 a6 ⟨kp, p, t, hc, fun hel => ?_, hrest⟩
    obtain ⟨hR', hM, hO, hVk⟩ := hP hel
    exact ⟨hR e p hR' hM hO, hVk⟩
  refine ⟨hQ, fun i s hiw hs hel' hnc => ?_, fun i s s' k1 k1' hi hiw hs hy hk1 hk1' hnc => ?_⟩
  · obtain ⟨hR', hM⟩ := hWin i s hiw hs hel'
    obtain ⟨hM', hO⟩ := hM (hmono i hnc)
    exact hR e s hR' hM' hO
  · refine CertiFFI.Programs.Signer.Function.Card.TrustVG.ownStepW_mono ?_
      (hOwn i s s' k1 k1' hi hiw hs hy hk1 hk1')
    intro k2 s2 kp p h hel
    obtain ⟨hR', hM, hVk⟩ := h hel
    obtain ⟨hM', hO⟩ := hM (hmono i hnc)
    exact ⟨hR e p hR' hM' hO, hVk⟩

/-- **The family form of `admissible_of_behaviour`.**
NOT CITABLE: D2049 full-window witness OPEN, AllocSmallIn OPEN. -/
theorem gAdmissible_of_behaviour : gAdmissible_of_behaviour_claim := by
  intro vvar vdso fa real _ D tidOf main L lb sealOff E Entry retOf Rd Rx Rw F hB x ys ks i0 s0 k e
    hE
  obtain ⟨hex, hrd, hwr, hrs, hst, hlz, hrg, hcs⟩ := hB.inputsAdmissible x ys ks i0 s0 k e hE
  exact ⟨hB.sealedAtEntries x ys ks i0 s0 k e hE, hex, fun va h => (hrd va h).1, hwr,
    fun va h => (hrd va h).2, (hB.footprintAtEntries x ys ks i0 s0 k e hE).low,
    (hB.footprintAtEntries x ys ks i0 s0 k e hE).noVvar, hrs, hst, hlz, hrg, hcs⟩

end CertiFFI.Programs.Signer.Function.Deploy
