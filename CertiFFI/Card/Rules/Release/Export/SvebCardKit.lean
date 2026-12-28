/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebCardKitDefs
public import IsaWitness.Release.Export.SvebRegFormStep
public import IsaWitness.Release.Export.SvebLdpRead
public import IsaWitness.Release.Export.SvebRetStep
public import IsaWitness.Release.Export.SvebStepHyps
public import IsaWitness.Forms.Export
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUser
public import IsaWitness.ModelIface.Arch.Export.SvebCardVal
/-!
# IsaWitness.Release.Export.SvebCardKit

Generic machinery for straight-line EL0 function cards (D1743: no program names).

* GPR-level step lemmas over `InstrFrame.endFp`: `regForm_gpr` (a register-form step sets one GPR
  from the GPR file), with the per-kind write shapes `logical_hW`/`logical_hWg` (shifted-register
  logical, shift 0), `sub_hWg`, `addAsr_hWg` (ADD with ASR #63), `ubfm_*`/`lsr_wr_gen` (LSR #63 via
  UBFM); `ldp_gpr` (64-bit LDP offset, little-endian through the model's `LdstKit.bigEnd`, value
  binding carried at the reachable states of the read); `normAddr_id` (a branch target below
  2^55 is not normalized). The RET step is `SvebRetArm.ret_gpr_K`.
* Value lemmas: `awc64` (`AddWithCarry` is `x + y + c`), `logical_wr`, `addSub_wr`, `lsr63`,
  `pairRegs_gpr`, `writeX64_gpr`, `rd64_of`, `gpr_of_endAgree`, `gpr_of_projRegs`.
* Re-exports for cards (`kit_*`): `hfw_of_fetch`, `hend_of`, the case-shape lemmas and the
  per-kind program equations, so a card cites only this module. They are aliases (each is proved
  by the original): do not re-prove them.
* Straight-line runs: `InLine`, `LineI`, `lineRank`, `stepSafe_line`, `line_entryToReturn`
  (`stepSafe_line` composed with `stepSplitG` and `entryToReturnG`).
-/

open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false

namespace V
open IsaWitness.Forms.Impl

end V

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

namespace U

end U

namespace P
open CertiFFI.Card.Rules.Release.Export.SvebM1b

theorem pbytes2_64 : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := by decide +kernel

end P

theorem idx_of {base : BitVec 64} {n k : Nat} (hn : 4 * n < 2 ^ 64) (hk : k < n) :
    (base + BitVec.ofNat 64 (4 * k) - base).toNat / 4 = k := by
  have : base + BitVec.ofNat 64 (4 * k) - base = BitVec.ofNat 64 (4 * k) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Straight-line step safety.** Each body step from index `k` reaches index `k + 1` (or, from
the last index, `ret` with the final invariant), and `ret` is outside the body. -/
theorem stepSafe_line (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (hn : 4 * n < 2 ^ 64) (hn0 : 0 < n)
    (hout : ¬ InLine base n ret)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) :
    StepSafeG step (LineI base n ret Inv Fin) (InLine base n) (lineRank base n) ret := by
  intro pc s t hin hpc hI hst
  rcases hI with ⟨k, hk, hpck, hinv⟩ | ⟨hr, _⟩
  · subst hpck
    by_cases hlk : k + 1 < n
    · obtain ⟨htp, hti⟩ := hbody k s t hlk hpc hinv hst
      refine ⟨Or.inl ⟨k + 1, hlk, htp, hti⟩, Or.inr ⟨⟨k + 1, hlk, htp⟩, ?_⟩⟩
      simp only [lineRank, htp, idx_of hn hlk, idx_of hn hk]
      omega
    · have hk1 : k = n - 1 := by omega
      subst hk1
      obtain ⟨htp, htf⟩ := hlast s t hpc hinv hst
      exact ⟨Or.inr ⟨htp, htf⟩, Or.inl htp⟩
  · exact absurd (hr ▸ hin) hout

/-- **Straight-line entry to return.** From index 0 with `Inv 0` and the oracle `Q`, a run
reaches `ret` with `Fin` and `Q`. -/
theorem line_entryToReturn (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hn : 4 * n < 2 ^ 64) (hn0 : 0 < n) (hout : ¬ InLine base n ret)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : OracleKeptG step Q)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∃ m t, RunG step m s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  have hs : InLine base n s.regs._PC := ⟨0, hn0, by simp [hpc]⟩
  have hI : LineI base n ret Inv Fin s.regs._PC s := Or.inl ⟨0, hn0, by simp [hpc], h0⟩
  obtain ⟨m, t, hrun, hret, hIt, hqt⟩ := entryToReturnG step _ (InLine base n) (lineRank base n)
    ret s (stepSplitG step _ _ _ ret Q
      (stepSafe_line step base ret n Inv Fin hn hn0 hout hbody hlast) hprog hkeep) hs ⟨hI, hq⟩
  refine ⟨m, t, hrun, hret, ?_, hqt⟩
  rcases hIt with ⟨k, hk, hpk, _⟩ | ⟨_, hf⟩
  · exact absurd ⟨k, hk, hret ▸ hpk⟩ hout
  · exact hf

/-! ## Re-exports for cards (G2: a card cites only card-interface modules) -/

section KitHend
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

end KitHend

end CertiFFI.Card.Rules.Release.Export.SvebM1b
