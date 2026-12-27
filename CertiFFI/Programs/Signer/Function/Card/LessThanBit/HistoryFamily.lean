/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNCProofs

/-! Specialize the family guard at the two limb pointers and return PC. -/
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Programs.Signer.Function.Card.ContractRepack
open OSWitness.Contract OSWitness.Machine OSWitness.Standard OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.UserView.Abi (Image)
set_option autoImplicit false

/-- Extra writes in a containing window remain checked at every address.
They need not be part of the two read-only operands. -/
theorem cardFamily_repack {E : Type} (base pa pb : E → VA) (Rw : E → VA → Prop) :
    GRepack (fun e => cardRd (pa e) (pb e)) (fun e => cardRx (base e)) Rw
      (fun e s => CardEntryS (base e) (pa e) (pb e) s ∧ ResidentX (base e) (pa e) (pb e) s ∧
        ∀ va, Rw e va → (IsaWitness.Std.Leak.el0WritePA? s va).isSome) := by
  intro e s regs mem ranges
  have sub (v) (hv : cardRd (pa e) (pb e) v ∨ cardRx (base e) v ∨ False) :
      cardRd (pa e) (pb e) v ∨ cardRx (base e) v ∨ Rw e v :=
    hv.imp_right (fun h => h.imp_right False.elim)
  obtain ⟨sys, res⟩ := cardEntryS_of_contract (base e) (pa e) (pb e) s regs mem
    ⟨fun v hv => ranges.leaf v (sub v hv), ranges.walks, fun v hv => ranges.read v (sub v hv),
      ranges.fetch, fun _ h => False.elim h⟩
  exact ⟨sys, res, ranges.write⟩

variable {vvar vdso : VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {F : VA → Prop} {base lb : VA} {img : Image} {off : Nat}

/-- Each entry fixes its own return address. The guard conversion must
also apply to alternative environment endpoints, not just the one used
by the family's own step. -/
theorem card_of_family {x : RealRun} {ys : List State} {ks : List LinuxK}
    (body : TrustVGBodyNC vvar vdso fa real D tidOf main lb off
      (fun (e : VA × VA × VA) u => ∃ a b c d f g h j,
        CardEntryU a b c d f g h j base e.1 e.2.1 e.2.2 lb img u)
      (fun e => e.2.2) (fun _ => F)
      (fun e s => CardEntryS base e.1 e.2.1 s ∧ ResidentX base e.1 e.2.1 s) x ys ks) :
    TrustVBodyNC vvar vdso fa real D tidOf main F base lb img off x ys ks := by
  intro i0 s0 a b c d f g h j pa pb ret prev el entry sealed
  obtain ⟨quiet, current, action⟩ :=
    body i0 s0 (pa, pb, ret) prev el ⟨a, b, c, d, f, g, h, j, entry⟩ sealed
  have convert (i) (nc : NoCallSince (linuxOS vvar vdso fa) real D (tidOf main)
      (PredT (linuxOS vvar vdso fa) F base pa pb) x main ys ks i0 i) :
      NoCallSince (linuxOS vvar vdso fa) real D (tidOf main)
        (PredTG (linuxOS vvar vdso fa) (fun _ => F)
          (fun e s => CardEntryS base e.1 e.2.1 s ∧ ResidentX base e.1 e.2.1 s)
          (pa, pb, ret)) x main ys ks i0 i := by
    apply NoCallSince.contra nc
    intro k s l p good he
    obtain ⟨⟨sys, res⟩, kept⟩ := good he
    exact ⟨sys, res, kept⟩
  refine ⟨quiet, fun i s w hs he nc => current i s w hs he (convert i nc), ?_⟩
  intro i s t k l lo win hs ht hk hl nc
  refine TrustVG.ownStepW_mono ?_ (action i s t k l lo win hs ht hk hl (convert i nc))
  intro _ _ _ _ good he
  obtain ⟨⟨sys, res⟩, kept⟩ := good he
  exact ⟨sys, res, kept⟩

/-- Keep the launch pin on the same view used for all pointer pairs.
The two deployment hypotheses still require independent producers. -/
theorem pinned_card_of_contract {L : Launcher} {Pin : RealRun → LinuxK → List State → Prop}
    (adm : GAdmissible vvar vdso fa real D tidOf main L lb off
      (fun (e : VA × VA × VA) u => ∃ a b c d f g h j,
        CardEntryU a b c d f g h j base e.1 e.2.1 e.2.2 lb img u)
      (fun e => e.2.2) (fun e => cardRd e.1 e.2.1) (fun _ => cardRx base)
      (fun _ _ => False) (fun _ => F))
    (contract : Contract vvar vdso fa real D tidOf main L Pin) :
    ∀ x, D.Executes x → ∃ ys ks k,
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        (linuxOS vvar vdso fa) real D tidOf main x k ys ks ∧ Pin x k ys ∧
      TrustVBodyNC vvar vdso fa real D tidOf main F base lb img off x ys ks := by
  intro x hx
  obtain ⟨k, ys, ks, view, pin, body⟩ := trustVGNC_of_contract _ _ _ real D tidOf main L Pin lb off
    (VA × VA × VA) _ _ _ _ _ _ (fun e s => CardEntryS base e.1 e.2.1 s ∧ ResidentX base e.1 e.2.1 s)
    (fun e => cardEntryS_of_contract base e.1 e.2.1) adm contract x hx
  exact ⟨ys, ks, k, view, pin, card_of_family body⟩

/-- The alternate weakening keeps even a pin that depends on the
kernel history. It starts from full trust on this same family. -/
theorem pinned_card_of_full_family {Pin : RealRun → LinuxK → List State → List LinuxK → Prop}
    (full : TrustVG.TrustVGP vvar vdso fa real D tidOf main lb off
      (fun (e : VA × VA × VA) u => ∃ a b c d f g h j,
        CardEntryU a b c d f g h j base e.1 e.2.1 e.2.2 lb img u)
      (fun e => e.2.2) (fun _ => F)
      (fun e s => CardEntryS base e.1 e.2.1 s ∧ ResidentX base e.1 e.2.1 s) Pin) :
    ∀ x, D.Executes x → ∃ ys ks k,
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        (linuxOS vvar vdso fa) real D tidOf main x k ys ks ∧ Pin x k ys ks ∧
      TrustVBodyNC vvar vdso fa real D tidOf main F base lb img off x ys ks := by
  intro x hx
  obtain ⟨k, ys, ks, view, pin, body⟩ :=
    trustVGPNC_of_trustVGP _ _ _ real D tidOf main lb off _ _ _ _ _ Pin full x hx
  exact ⟨ys, ks, k, view, pin, card_of_family body⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
