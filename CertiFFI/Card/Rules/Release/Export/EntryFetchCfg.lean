/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserFetchPayload

public section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

private theorem s1Enabled_ifetch_eq_gpr' {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (u : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_IFETCH) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- Rebuild the actual fetch descriptor at the current state, with no
constraint on a previous draw or on previous descriptor bytes. -/
theorem fetchScopeAt {u : State} {c : Translate.Cfg}
    (hCE : CycleExecReady u) (hc : Translate.cfgAt u u.regs._PC = some c)
    (hdesc : ∀ a ∈ (Translate.translate c (Translate.memOf u) fetchAccess u.regs._PC).reads,
      ∀ i < 8, (u.mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) :
    ∃ acc : AccessDescriptor, ifetchAcc u = some acc ∧ Translate.InScope u u.regs._PC acc c := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨a, ha, hty, hel, hss, hfa, htx, hnf, hff, hls, hta, ha32⟩ := hEC.ifetchAcc_scoped_step hCE
  obtain ⟨_, hFacts⟩ := hTF.cfgAt_facts hc
  have hSec0 : IsaWitness.Std.Mem.security0 u.regs = .SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    simp only [hCE.2.1, hCE.2.2.1, hCE.2.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  refine ⟨a, ha, ?_⟩
  exact {
    cfg := hc, el0 := hel, nonsecure := hss, kind := .inr (.inl hty)
    plain := ⟨htx, hnf, hff, hls, hta, ha32⟩
    s1on := by rw [hty, s1Enabled_ifetch_eq_gpr' hFacts.v1]; exact hFacts.s1
    execEL0 := hCE.1.user.el0, aarch64 := hCE.1.user.aarch64
    aa64el0 := hCE.1.user.aa64el0, noA32 := hCE.1.user.noAArch32Above
    curSS := by
      rw [hss]
      exact IsaWitness.Std.Leak.FetchND.V3.currentSecurity _ hCE hSec0
    noSPE := hCE.1.off.speIdle
    debugQuiet := hMH.el0_scope_debug hCE.1.user hCE.1.off hCE.2.1 hSec0
    descMem := by
      rw [hfa]
      intro a h i hi
      obtain ⟨h1, h2⟩ := hdesc a h i hi
      simp only [Translate.isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
      exact ⟨h1, h2⟩ }

end CertiFFI.Card.Rules.Release.Export.SvebM1b
