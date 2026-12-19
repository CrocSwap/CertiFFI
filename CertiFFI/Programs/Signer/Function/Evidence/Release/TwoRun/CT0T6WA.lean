/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Pub
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W2J

/-!
# `Release.TwoRun.CT0T6WA`: `ct0V_of_words` at the CT0 card's first word (stage-2 witness)

Every premise of `CT0T6.ct0V_of_words` discharged at `N = 1` for card-shaped labels: the decode
label `DX` at CT0's word 0 (`LDP x8, x11, [x1, #8]`, at `stK`'s `PC`), public set
`pubX = pubW ++ ctlReads` (`CyclePubOK` by `decide`), secret memory `secK`, start label `L0` over
the two real entry states `stK true` / `stK false` (which differ in a secret limb byte,
`secret_differs`), end label `L1` (word 1's S3 start after the real cycle). `L1`'s register
invariant is `True`: the card's end label pins no register invariant at this word, and `L1.sinv`
carries the end facts (`EndCore`) and word 1's cycle start.

`ct0V_witness_stK`: the claim at the two different entries; `ct0V_witness_nonvacuous`: its
hypotheses hold there jointly.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3 IsaWitness.Release.Export
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6WA
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- The labels: `L0` before word 0, `L1` after it. -/
noncomputable def LX : Nat → SLab
  | 0 => L0
  | _ + 1 => L1

private theorem rn_mem (hn : CT0LdpCard.x0F.Rn.toNat < 31) :
    Loc.gpr ⟨CT0LdpCard.x0F.Rn.toNat, hn⟩ ∈ pubX := by
  have e : (⟨CT0LdpCard.x0F.Rn.toNat, hn⟩ : Fin 31) = ⟨1, by decide⟩ :=
    Fin.ext (show CT0LdpCard.x0F.Rn.toNat = 1 by decide)
  rw [e]; decide

/-- **The stage-2 witness**: `ct0V_of_words` at `N = 1`, all premises discharged. -/
theorem ct0V_witness {real : Type} [SailReal real] [SailReal.Laws real] :
    CT0ClaimV real IsaWitness.Release.Export.FormInventory.fullInventory eraseValue LX 1 := by
  refine ct0ClaimV_iff.mpr ?_
  refine CT0T6.ct0V_of_words (D := fun _ => DX) (E := fun _ => EW pubX pubMemX)
    (w := fun _ => wW) ?hdec ?hok ?hsee ?hup ?hprog ?hElab ?hDlow ?hLinv ?hDinv ?hcore ?hend
    ?hfrR ?hfrF ?hwalk ?hpcPub ?hpub ?hpubL ?hpubR
  all_goals intro k hk
  all_goals obtain rfl : k = 0 := by omega
  · exact hdecW (by decide) (by decide) hsubPX higpX rn_mem
  · exact fun s hs => hokW s hs
  · exact hseeX
  · exact fun s t hs hc => hupX s t hs hc
  · exact fun s hs => hprogX s hs
  · exact l1_lab.symm
  · exact fun s s' h => hDlowW s s' h
  · exact fun _ => trivial
  · exact fun r h => hDinvW r h
  · exact fun s hs => hcoreW s hs
  · exact fun s hs => hendW s hs
  · exact hfrRW (fun s t h hk hc => CT0T6W2J.jX_obsKeep h hk hc)
  · exact hfrFW (fun s t h hk hc => CT0T6W2J.jX_obsKeep h hk hc)
  · exact hwalkW hsubPX higpX
  · exact hpcPubX
  · exact hpubX
  · exact hpubLX
  · exact hpubRX

/-- The two entry states are related at `L0`. -/
theorem sLow_stK : SLow (LX 0) (stK true) (stK false) :=
  ⟨low_stK true false, stK_mem true, stK_mem false⟩

/-- **The witness at the two different entries** (`ct0ClaimV_iff`): every one-cycle run from
`stK true` has a partner run from `stK false` (whose secret limb byte differs) with the same
observations, ending related at `L1`. -/
theorem ct0V_witness_stK {real : Type} [SailReal real] [SailReal.Laws real] (t : State)
    (ht : RunG (UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory) 1 (stK true) t) :
    ∃ t', RunG (UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory) 1 (stK false)
        t' ∧
      SameObs eraseValue (stK true) t (stK false) t' ∧ SLow L1 t t' :=
  ct0ClaimV_iff.mp (ct0V_witness (real := real)) (stK true) (stK false) t sLow_stK ht

/-- **Non-vacuity at two different entries.** `CT0ClaimV real inv er L N` is
`∀ s s' t, SLow (L 0) s s' → RunG (UserCycle real inv) N s t → ∃ t', RunG … N s' t' ∧ …`.
Its hypotheses hold jointly at `s = stK true`, `s' = stK false` (`N = 1`, `L = LX`,
`inv = fullInventory`): the first conjunct is `SLow (LX 0) s s'`, the second the secret
difference of `s` and `s'` (byte `0x20008`, secret by `secK`), the third the run hypothesis
`RunG … 1 s t`, and the fourth a run from `s'` too. (`CT0ClaimV` is not exposed outside its
module; `ct0V_witness_stK` applies it through `ct0ClaimV_iff`.) -/
theorem ct0V_witness_nonvacuous {real : Type} [SailReal real] [SailReal.Laws real] :
    SLow (LX 0) (stK true) (stK false) ∧
      (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK 0x20008 ∧
        (stK true).mem.get? 0x20008 ≠ (stK false).mem.get? 0x20008) ∧
      (∃ t, RunG (UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory) 1
        (stK true) t) ∧
      ∃ t', RunG (UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory) 1
        (stK false) t' := by
  obtain ⟨t, ht⟩ := hprogX (real := real) (stK true) (stK_mem true)
  obtain ⟨t', ht'⟩ := hprogX (real := real) (stK false) (stK_mem false)
  exact ⟨sLow_stK, secret_differs, ⟨t, .succ ht (.zero t)⟩, t', .succ ht' (.zero t')⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6WA
