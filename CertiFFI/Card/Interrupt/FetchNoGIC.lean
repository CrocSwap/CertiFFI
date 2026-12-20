/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.EarlyFetch
public import CertiFFI.Card.Interrupt.InputFrame
import CertiFFI.Card.Rules.Release.Export.S3RebuildR

/-!
# `Card.Interrupt.FetchNoGIC`: every successful fetch alternative is RAM

For the state's own PC: under a residual-free EL0 fetch translation and the
Y access contract on the code region, EVERY successful alternative of the
fetch translation (not only the deterministic outcome) has a RAM-backed
physical address, hence one outside the GIC window. When every alternative
faults the statement is vacuous. A page that is executable device memory has
a residual, so it is excluded by the residual-free hypothesis, not by this
conclusion.

`FetchOffGIC s` is the body of IsaWitness `Origins.NoGICFetch s s.regs._PC`
(introduced at IsaWitness 0c044fd85, not at this repository's pin), stated
here unfolded. `ofReady` gets it from the fetch hypothesis the interrupt
cards already hold at every user step (`FetchReadyAt`, whose mapped case
has every alternative successful and off MMIO), and `ofReset` moves it
across the SEE reset that starts a machine cycle.
-/

public section
namespace CertiFFI.Card.Interrupt.FetchNoGIC
open OSWitness.Machine (VA)
open OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
set_option autoImplicit false

/-- Every successful alternative of the EL0 fetch translation at the PC is
RAM-backed. -/
theorem fetchRam {s : State} {P : VA → Prop} {l : LinuxK}
    (clean : ∀ c, cfgAt s s.regs._PC = some c →
      (translate c (memOf s) fetchAccess s.regs._PC).residuals = [])
    (access : EntryY.AccessOK (TagClosed P) l s)
    (code : P s.regs._PC) :
    ∀ c, cfgAt s s.regs._PC = some c →
      ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → BackedRam s pa := by
  intro c hc alt ha pa attrs nG gp out
  rcases S3RebuildR.fetch_alts_cases c (memOf s) _ (clean c hc) with ⟨p,up,ok⟩ | ⟨k,lvl,fault⟩
  · obtain ⟨a,n,g,alts⟩ := S3RebuildR.okResult_alts ok
    rw [alts,List.mem_singleton] at ha
    subst alt
    cases out
    have tr : el0FetchPA? s s.regs._PC = some pa := by
      unfold el0FetchPA?
      unfold fetchAccess at ok
      simp only [hc,Option.bind_eq_bind,Option.bind_some,ok,pure]
    exact (access.ram _ _ ⟨_,code,rfl⟩ (.inr (.inr tr))).1
  · rw [fault alt ha] at out
    cases out

/-- Every successful alternative of the EL0 fetch translation at the PC is
outside the GIC window. -/
theorem fetchNoGIC {s : State} {P : VA → Prop} {l : LinuxK}
    (clean : ∀ c, cfgAt s s.regs._PC = some c →
      (translate c (memOf s) fetchAccess s.regs._PC).residuals = [])
    (access : EntryY.AccessOK (TagClosed P) l s)
    (code : P s.regs._PC) :
    ∀ c, cfgAt s s.regs._PC = some c →
      ∀ alt ∈ (translate c (memOf s)
        { fetch := true, read := false, write := false, aligned := true } s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → pa >>> 16 ≠ ArmFull.Functions.GIC_BASE.toNat := by
  intro c hc alt ha pa attrs nG gp out hg
  have ram := (fetchRam clean access code c hc alt ha pa attrs nG gp out).2
  unfold isMMIO at ram
  rw [hg] at ram
  simp at ram

/-- Every successful alternative of the EL0 fetch translation at the state's
PC has a physical address outside the GIC window. -/
def FetchOffGIC (s : State) : Prop :=
  ∀ c, cfgAt s s.regs._PC = some c →
    ∀ alt ∈ (translate c (memOf s)
      { fetch := true, read := false, write := false, aligned := true } s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        pa >>> 16 ≠ ArmFull.Functions.GIC_BASE.toNat

/-- From the access contract, at one state. -/
theorem FetchOffGIC.ofAccess {s : State} {P : VA → Prop} {l : LinuxK}
    (clean : ∀ c, cfgAt s s.regs._PC = some c →
      (translate c (memOf s) fetchAccess s.regs._PC).residuals = [])
    (access : EntryY.AccessOK (TagClosed P) l s)
    (code : P s.regs._PC) : FetchOffGIC s := fetchNoGIC clean access code

/-- From the cycle's fetch hypothesis: its mapped case has every alternative
successful and off MMIO, its fault case has no successful alternative. -/
theorem FetchOffGIC.ofReady {s : State} (h : FetchReadyAt s) : FetchOffGIC s := by
  obtain ⟨c,acc,hyp,_⟩ := h
  have fa := IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access hyp.hacc
  intro c' hc alt ha pa attrs nG gp out hg
  cases hyp.tr with
  | mapped sc _ ok =>
    obtain rfl := Option.some.inj (sc.cfg.symm.trans hc)
    obtain ⟨pa',a,g,p,o,mmio,_,_⟩ := ok alt (by rw [fa]; exact ha)
    rw [o] at out
    cases out
    have m := mmio 0 (by decide)
    unfold isMMIO at m
    rw [Nat.add_zero,hg] at m
    simp at m
  | fault k lvl sc _ f =>
    obtain rfl := Option.some.inj (sc.cfg.symm.trans hc)
    rw [f alt (by rw [fa]; exact ha)] at out
    cases out

/-- The SEE reset changes neither the PC, the translation configuration
nor memory. -/
theorem FetchOffGIC.ofReset {s : State} (h : FetchOffGIC (OSWitness.Machine.resetSeeV42 s)) : FetchOffGIC s := by
  intro c hc
  exact h c (((WalkFrame.reset s).cfg s.regs._PC).trans hc)

end CertiFFI.Card.Interrupt.FetchNoGIC
end
