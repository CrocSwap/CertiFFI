/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.WitnessType
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed
/-!
D2493 selected-view guard proofs. The card theorem still supplies its complete
result. On that very view a changed low-half byte would require a permitted
write or a scratch slot of depth zero. Neither exists for lessThanBit.
These lemmas do not provide the nonempty joint exercise.
-/
public section
namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false
set_option maxHeartbeats 3500000
private theorem noSlot (sp va : BitVec 64)
    (h : False ∨ CertiFFI.Generic.Card.StackScratch sp 0 va) : False := by
  rcases h with h | ⟨k, hk, _⟩
  · exact h
  · exact Nat.not_lt_zero _ hk

theorem selectedOwSigner : phasec_selected_ow% card_v1C'_signer
    "concl→∃k0∃ys∃ks.2→→.2→" := by
  intro r path fp f E img ht x hx
  obtain ⟨k0, ys, ks, h⟩ := card_v1C'_signer r path fp f E img ht x hx
  refine ⟨k0, ys, ks, h, ?_⟩
  have hc := h.2
  rintro ⟨_, hbad⟩
  obtain ⟨i0, s0, kE, a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret, hs0, hk0, hel0, hU, hseal, hF,
    i, hw, hlen, hnb, hns, _, j, s, s', k, k', kp, p, hlo, hhi, hs, hy, hk, hk',
    henv, hend, hcyc, hel, hel', va, hl, hn, _⟩ := hbad
  have how := (hc i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hk0 hel0 hU hseal hF
    i hw hlen hnb hns).2 j s s' k k' kp p hlo hhi hs hy hk hk' henv hend hcyc hel hel'
  exact noSlot _ va (how va hl hn)

theorem selectedOwLaunched : phasec_selected_ow% card_v1C_launched_closed
    "concl→∃k0∃ys∃ks.2.2→→.2→" := by
  intro r path fp f E img ht x hx
  obtain ⟨k0, ys, ks, h⟩ := card_v1C_launched_closed r path fp f E img ht x hx
  refine ⟨k0, ys, ks, h, ?_⟩
  have hc := h.2.2
  rintro ⟨_, _, hbad⟩
  obtain ⟨i0, s0, kE, a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret, hs0, hk0, hel0, hU, hseal, hF,
    i, hw, hlen, hnb, hns, _, j, s, s', k, k', kp, p, hlo, hhi, hs, hy, hk, hk',
    henv, hend, hcyc, hel, hel', va, hl, hn, _⟩ := hbad
  have how := (hc i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hk0 hel0 hU hseal hF
    i hw hlen hnb hns).2 j s s' k k' kp p hlo hhi hs hy hk hk' henv hend hcyc hel hel'
  exact noSlot _ va (how va hl hn)

end CertiFFI.Programs.Signer.Runtime
