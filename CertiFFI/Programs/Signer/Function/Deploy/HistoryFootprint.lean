/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract

public section
namespace CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A footprint may contain extra bytes outside all three access sets.
Admissible checks raw address separation for such a byte. -/
theorem Admissible.extend_footprint {vvar : VA} {L : Launcher} {W : WinSpec} {tid : Nat}
    {k : LinuxK} {s : State} (ok : Admissible vvar L W tid k s) (va : VA)
    (low : va.getLsbD 55 = false) (v : ¬ InBuffers [⟨vvar, vvarLen⟩] va)
    (fields : ∀ a, k.rseqReg tid = some a → ¬ InBuffers (linuxRseq a.1).kernelFields va)
    (stack : ¬ k.stackReserve va) (lazy : ¬ k.lazyFree va) :
    Admissible vvar L {W with F := fun u w => W.F u w ∨ w = va} tid k s := by
  refine ⟨ok.sealed, ok.exec, ok.readOK, ok.writeOK, fun w h => .inl (ok.inF w h),
    ?_, ?_, ?_, ?_, ?_, ok.residentAtEntry, ok.rseqCsClear⟩
  · rintro w (h | rfl)
    · exact ok.low w h
    · exact low
  · rintro w (h | rfl)
    · exact ok.noVvar w h
    · exact v
  · rintro a ha w (h | rfl)
    · exact ok.noRseq a ha w h
    · exact fields a ha
  · rintro w (h | rfl)
    · exact ok.noStack w h
    · exact stack
  · rintro w (h | rfl)
    · exact ok.noLazy w h
    · exact lazy

/-- A necessary condition on the one view selected by Contract. Even a
byte outside the original footprint must pass the tag-aware exclusion
if the footprint could be extended by that byte. -/
theorem Contract.excludes_alias {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main : Nat} {L : Launcher}
    {Pin : RealRun → LinuxK → List State → Prop}
    (contract : Contract vvar vdso fa real D tidOf main L Pin) (x : RealRun)
    (hx : D.Executes x) :
    ∃ k0 ys ks, Card.LessThanBit.SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main
      x k0 ys ks ∧ Pin x k0 ys ∧
      ∀ (W : WinSpec) (i : Nat) (s : State) (k : LinuxK),
        prevState x main ys i = some s → s.regs.PSTATE.EL = 0#2 → ks[i]? = some k →
        W.entry (userSide s) → Admissible vvar L W (tidOf main) k s →
        ∀ a, k.rseqReg (tidOf main) = some a →
        ∀ va : VA, va.getLsbD 55 = false → ¬ InBuffers [⟨vvar, vvarLen⟩] va →
        ¬ InBuffers (linuxRseq a.1).kernelFields va → ¬ k.stackReserve va → ¬ k.lazyFree va →
        ¬ InBuffersT (linuxRseq a.1).kernelFields va := by
  obtain ⟨k0, ys, ks, view, pin, windows⟩ := contract x hx
  refine ⟨k0, ys, ks, view, pin, ?_⟩
  intro W i s k hs el hk entry ok a reg va low v raw stack lazy
  have extra := ok.extend_footprint va low v (by
    intro a' reg'
    cases Option.some.inj (reg.symm.trans reg')
    exact raw) stack lazy
  have body := windows {W with F := fun u w => W.F u w ∨ w = va} i s k hs el hk entry extra
  exact ((body.1 k hk).1.rseq a reg).2 va (.inr rfl)

end CertiFFI.Programs.Signer.Function.Deploy
end
