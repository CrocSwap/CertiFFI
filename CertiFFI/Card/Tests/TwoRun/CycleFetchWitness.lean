/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchAt
public import CertiFFI.Card.Rules.Release.Export.FetchFrame68
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
public import CertiFFI.Card.Rules.Release.TwoRun.SBridge

/-!
# `Release.TwoRun.CycleFetchWitness`: `SFetchPairAt` is satisfiable (C6 b3.3)

Non-vacuity of the narrowed OPEN premise `SFetchPairAt` (boss (A)). At `W11.st` (the joint D2
witness state: EL0, AArch64, EL2&0, debug off, the word `0x91000000` at a mapped PC) the fetch
only appends to the event log, whether it returns or raises (`fetch_mapped_noData`). So on the
label `w11Lab` whose state invariant is `· = W11.st` (both runs start at `W11.st`), with the end
labels' invariant `True`, the fetch pairs: `sFetchPairAt_w11`. `w11Lab_nonempty`: that label
relates `W11.st` to itself. Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open CertiFFI.Card.Tests.State.W11 (st)
set_option autoImplicit false

/-- The register label of the witness: `cyclePubE` public, all memory public, no invariant. -/
@[expose] noncomputable def w11Reg : Lab :=
  { pub := cyclePubE, pubMem := fun _ => True, inv := fun _ => True }

/-- The witness label: both runs at `W11.st`. -/
@[expose] noncomputable def w11Lab : SLab := { lab := w11Reg, sinv := fun s => s = st }

/-- The witness end label: the same registers, no state invariant. -/
@[expose] noncomputable def w11End : SLab := { lab := w11Reg }

theorem w11_pc : st.regs._PC = 0#64 := by decide +kernel

theorem w11_cfgRegime : (match cfgAt st 0#64 with
    | some c => (match c.regime with | .Regime_EL20 => true | _ => false)
    | none => false) = true := by decide +kernel

theorem w11_ss : st.regs.PSTATE.SS = 0#1 := by decide +kernel

theorem w11_aligned : st.regs._PC.toNat % 4 = 0 := by rw [w11_pc]; decide

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem w11_regime : runVal (TranslationRegime EL0) st = some .Regime_EL20 := by
  have h := w11_cfgRegime
  cases hc : cfgAt st 0#64 with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    dsimp only at h
    obtain ⟨_, fs⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc
    rw [fs.regime]
    cases hr : c.regime <;> rw [hr] at h <;> first | rfl | cases h

variable [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]

  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

/-- At `W11.st` the fetch at `_PC` only appends to the event log (returning or raising). -/
theorem w11_fetch_events : ∃ δ, (resultState
    ((__FetchInstr st.regs._PC : SailM (__InstrEnc × BitVec 32)) st)).events.toList =
      st.events.toList ++ δ := by
  obtain ⟨c, acc, run, good, -⟩ := CertiFFI.Card.Tests.State.W11.fetch
  have off := CertiFFI.Card.Tests.State.W11.off
  have hIn : InScope st st.regs._PC acc c := by cases run.tr <;> assumption
  have sc : FetchScope st :=
    ⟨⟨run.el0, run.aarch64, run.hnoIllegal, w11_aligned, w11_ss⟩, off.mdscr.1,
      acc, c, run.hacc, hIn⟩
  have hfw : fetchWord? st st.regs._PC = some 0x91000000#32 := by
    have hw : IsaWitness.Release.Export.CodeFetchView.codeWord 0x00#8 0x00#8 0x00#8 0x91#8 =
        0x91000000#32 := by decide
    rw [← hw]
    exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code
      CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.code_st
  refine IsaWitness.Std.Leak.FetchND.V3.fetch_mapped_noData st sc c hIn.cfg ?_ _ hfw
    w11_regime
    off.mdscr.2 (IsaWitness.Std.Leak.FetchND.V3.hde_of_off off) |>.imp fun δ h => h.1
  rw [← fa.ifetchAcc_access run.hacc]
  intro alt hm
  obtain ⟨-, a, g, p, out⟩ := good alt hm
  exact ⟨0x20000, a, g, p, out,
    (CertiFFI.Card.Tests.State.W11.backed (0x20000 + 0) (by omega)).2⟩

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

omit [IsaWitness.ModelIface.ModelFacts.ForArch] fa
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts] in
/-- The witness label relates `W11.st` to itself. -/
theorem w11Lab_nonempty : SLow w11Lab st st := slow_refl (S := w11Lab) trivial rfl

/-- **`SFetchPairAt` is satisfiable**: on `w11Lab` (both runs at `W11.st`) the fetch pairs. -/
theorem sFetchPairAt_w11 (er : Event → Event) :
    SFetchPairAt er w11Lab w11End w11End (fun _ => True) := by
  intro s s' hs
  have e1 : s = st := hs.2.1
  have e2 : s' = s := hs.2.2.trans e1.symm
  rw [e2]
  obtain ⟨δ, hδ⟩ := w11_fetch_events
  rw [← e1] at hδ
  unfold SPairAt
  cases h : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s with
  | ok a t =>
    rw [h] at hδ
    exact ⟨⟨rfl, trivial⟩, ⟨δ, δ, hδ, hδ, rfl⟩,
      slow_refl (S := w11End) trivial trivial⟩
  | error e t =>
    rw [h] at hδ
    exact ⟨rfl, ⟨δ, δ, hδ, hδ, rfl⟩, slow_refl (S := w11End) trivial trivial⟩

end CertiFFI.Card.Rules.Release.TwoRun
