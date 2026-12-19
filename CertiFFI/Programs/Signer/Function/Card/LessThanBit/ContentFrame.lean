/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ContentView
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ContentFrame

Doug D2376/D2387, piece V3a-2 (sve-b): the content-view invariant `XC` carried along the card's
line. No new join invariant is needed. `card_v1T`'s line already carries `FrameInv` (F4), whose
content half says that every low byte of `F` has, at the line state, the content it had at the
card entry. Since `Fc ⊆ F` and `F` is low (`CertiFFI.Card.LowHalfFootprint`), `XC` at the entry gives `XC` at
every line state (`xc_of_frameInv`). The three transfers of `XC` are then `FrameInv`'s own, which
`LessThanBitFrame` already discharges:
- own cycle: `body_read_frame`;
- resume: `ViewKept`;
- env chain: TrustV B3.

`xc_of_contentEq` is the one-step form, with `xc_of_viewKept` as its special case.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Linux (linuxOS)

section ContentFrame
variable (O : OSContract)

/-- **XC across equal content on `Fc`.** -/
theorem xc_of_contentEq {k k' : O.K} {u u' : UserSide}
    {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hk : ∀ va, InFc base pa pb va → O.space.content k' u' va = O.space.content k u va)
    (hC : CodeC O base k u) (hD : DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k u) :
    CodeC O base k' u' ∧ DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k' u' := by
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := hC j hj
    have e0 := hk _ (inFc_code (base := base) (pa := pa) (pb := pb) hj (i := 0) (by omega))
    simp only [BitVec.add_zero] at e0
    exact ⟨e0.trans c0, (hk _ (inFc_code hj (i := 1) (by omega))).trans c1,
      (hk _ (inFc_code hj (i := 2) (by omega))).trans c2,
      (hk _ (inFc_code hj (i := 3) (by omega))).trans c3⟩
  · obtain ⟨d0, d1⟩ := hD i hi
    exact ⟨(hk _ (.inr ⟨i, hi, .inl rfl⟩)).trans d0, (hk _ (.inr ⟨i, hi, .inr rfl⟩)).trans d1⟩

end ContentFrame

/-- **XC along the line** (V3a-2). At a line state `s` whose `FrameInv` holds against the entry
`s0` (as `card_v1T`'s conclusion gives at every index of the card's window), `XC` at the entry
gives `XC` at `s`: `Fc ⊆ F`, `F` is low, and `FrameInv` keeps the content of every low byte of
`F`. No residency hypothesis at either state. -/
theorem xc_of_frameInv {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {F : VA → Prop}
    {s0 s : State} {kE k : OSWitness.Linux.LinuxK}
    {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hFlow : CertiFFI.Card.LowHalfFootprint F) (hFc : ∀ va, InFc base pa pb va → F va)
    (hfr : FrameInv vvar vdso fa F s0 kE k s)
    (hC : CodeC (linuxOS vvar vdso fa) base kE (userSide s0))
    (hD : DataC (linuxOS vvar vdso fa) pa pb a0 a1 a2 a3 b0 b1 b2 b3 kE (userSide s0)) :
    CodeC (linuxOS vvar vdso fa) base k (userSide s) ∧
      DataC (linuxOS vvar vdso fa) pa pb a0 a1 a2 a3 b0 b1 b2 b3 k (userSide s) :=
  xc_of_contentEq (linuxOS vvar vdso fa)
    (fun va hin => hfr.2.1 va (hFc va hin) (hFlow va (hFc va hin))) hC hD

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
