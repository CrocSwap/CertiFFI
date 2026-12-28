/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.S3RebuildR
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit14
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.RetryNop

/-!
# `Release.Export.D2049.SvebKit28`: D2049 witnesses for `S3RebuildR` (D2376 V3a-3c)

The resident case of each `S3RebuildR` claim, at real states:
* `NextWordFactsR` (all fields; `hword`'s premise met: the fetch at the PC returns a word) at
  lessThanBit's CT0 entry (`LineCertS3.next0`, word 0 `LDP`), through `nwfR_of` (a resident
  `NextWordFacts` gives `NextWordFactsR`: no residual and backed, non-MMIO fetch bytes from the
  successful fetch); `hretry`'s premise at the NOP state (`RetryNop.nextWordFacts_hretry_witness`);
* `fetch_alts_cases` and `okResult_alts`: the CT0 entry's fetch translation (no residual; one
  successful alternative);
* `wordPrem_of_reads`: the CT0 entry, whose one successful alternative reads word 0;
* `s3RebuildR`: the two-word CT0 line's real LDP user cycle (`SvebKit14.w_s3Rebuild`'s data),
  word 1's `NextWordFacts` given as `NextWordFactsR`.
The faulting case (`S3RebuildR.FaultStart`) is a conclusion, so it needs no witness here.
-/

open IsaWitness.Release.Export.CodeFetchView (fetchByte_of_read fetchWord_of_code)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildR (NextWordFactsR okResult_alts)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit28
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildR
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (next0 ls64_s0)

section Closed
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts
  arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1
  arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved
  arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0
  arch_Fetch_Receipt_Lo32_Open

/-- A resident `NextWordFacts` gives `NextWordFactsR`, and the fetch translation at the PC
succeeds (with no residual). -/
private theorem nwfR_of {inv : InventoryWitnesses} {u : State} {b0 b1 b2 b3 : BitVec 8}
    (N : NextWordFacts inv u b0 b1 b2 b3) :
    NextWordFactsR inv u b0 b1 b2 b3 ∧ ∃ (c : Cfg) (acc : AccessDescriptor) (pa : Nat)
      (up : Option LeafUpdate), ifetchAcc u = some acc ∧ InScope u u.regs._PC acc c ∧
      okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) ∧
      (translate c (memOf u) fetchAccess u.regs._PC).residuals = [] ∧
      fetchWord? u u.regs._PC = some (codeWord b0 b1 b2 b3) ∧
      ∀ alt ∈ (translate c (memOf u) (accessOf acc true) u.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          readWordLE (applyUpdate c.ee u.mem alt.update) pa = codeWord b0 b1 b2 b3 := by
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hfw := fetchWord_of_code N.hcode
  obtain ⟨pa, up, x0, x1, x2, x3, hok, -, g0, g1, g2, g3, -⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_physBytes u _ c hIn.cfg
      N.hal _ hfw
  have hbyte : ∀ i < 4, ∃ b, el0FetchByte? u (u.regs._PC + BitVec.ofNat 64 i) = some b := by
    obtain ⟨r0, r1, r2, r3, y0, y1, y2, y3⟩ := N.hcode
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · refine ⟨b0, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact fetchByte_of_read r0 y0
    · exact ⟨b1, fetchByte_of_read r1 y1⟩
    · exact ⟨b2, fetchByte_of_read r2 y2⟩
    · exact ⟨b3, fetchByte_of_read r3 y3⟩
    · omega
  have hres := IsaWitness.Release.Export.WordRunOfCode.residuals_nil_of_fetch_ok _ _ _ hok
  have mmio : ∀ i < 4, isMMIO (pa + i) = false := by
    intro i hi
    obtain ⟨hci, hoki⟩ :=
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_translateLane u _ c
        hIn.cfg N.hal pa up hok i hi
    obtain ⟨b, hb⟩ := hbyte i hi
    exact IsaWitness.Release.Export.WordRunOfCode.notMMIO_of_fetchByte hci hoki hb
  have backed : ∀ i < 4, ((applyUpdate c.ee u.mem up).get? (pa + i)).isSome := by
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · show ((applyUpdate c.ee u.mem up).get? (pa + 0)).isSome = true
      rw [Nat.add_zero, g0]; rfl
    · show ((applyUpdate c.ee u.mem up).get? (pa + 1)).isSome = true
      rw [g1]; rfl
    · show ((applyUpdate c.ee u.mem up).get? (pa + 2)).isSome = true
      rw [g2]; rfl
    · show ((applyUpdate c.ee u.mem up).get? (pa + 3)).isSome = true
      rw [g3]; rfl
    · omega
  have hword : readWordLE (applyUpdate c.ee u.mem up) pa = codeWord b0 b1 b2 b3 :=
    Option.some.inj ((IsaWitness.ModelIface.Arch.S3Fetch.Facts.fetchWord_readWordLE u _ c pa up
      hIn.cfg N.hal hok mmio backed).symm.trans hfw)
  have hacc' : accessOf acc true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access hacc
  obtain ⟨at', nG, gp, halts⟩ := okResult_alts hok
  refine ⟨⟨⟨c, acc, hacc, hIn, hoa, hres, ?_⟩, N.hal, ?_, N.hcls, N.hldxp, N.himp, N.hesb,
    N.h357, N.hretry⟩, c, acc, pa, up, hacc, hIn, hok, hres, hfw, ?_⟩
  · intro pa' up' h i hi
    rw [hok] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨mmio i hi, backed i hi⟩
  · intro x hx
    rw [hfw] at hx
    exact (Option.some.inj hx).symm
  · intro alt hm pa' a g p ho
    rw [hacc', halts, List.mem_singleton] at hm
    subst hm
    simp only [Outcome.ok.injEq] at ho
    obtain ⟨rfl, -⟩ := ho
    exact hword

/-- D2049 joint witness of: S3RebuildR.NextWordFactsR fields `hcfg`, `hal`, `hcls`, `hldxp`,
`himp`, `hesb`, `h357` (the CT0 entry). -/
theorem w_nextWordFactsR :
    ∃ (inv : InventoryWitnesses) (u : State) (b0 b1 b2 b3 : BitVec 8),
      NextWordFactsR inv u b0 b1 b2 b3 :=
  ⟨_, _, _, _, _, _, (nwfR_of next0).1⟩

/-- D2049 joint witness of: S3RebuildR.NextWordFactsR.hword (the fetch at the CT0 entry returns
word 0). -/
theorem w_nextWordFactsR_hword :
    ∃ (inv : InventoryWitnesses) (u : State) (b0 b1 b2 b3 : BitVec 8),
      NextWordFactsR inv u b0 b1 b2 b3 ∧ ∃ x, fetchWord? u u.regs._PC = some x := by
  obtain ⟨N, _, _, _, _, _, _, _, _, hfw, _⟩ := nwfR_of next0
  exact ⟨_, _, _, _, _, _, N, _, hfw⟩

/-- D2049 joint witness of: S3RebuildR.NextWordFactsR.hretry (the NOP state). -/
theorem w_nextWordFactsR_hretry :
    ∃ (inv : InventoryWitnesses) (u : State) (b0 b1 b2 b3 : BitVec 8),
      NextWordFactsR inv u b0 b1 b2 b3 ∧
      ∃ f0 f, classifyForm (codeWord b0 b1 b2 b3) = some f0 ∧
        classifyFormAbove f0.seeIndex (codeWord b0 b1 b2 b3) = some f := by
  obtain ⟨inv, u, b0, b1, b2, b3, N, r⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.RetryNop.nextWordFacts_hretry_witness
  exact ⟨inv, u, b0, b1, b2, b3, (nwfR_of N).1, r⟩

/-- D2049 joint witness of: S3RebuildR.NextWordFactsR.mk._flat_ctor (the CT0 entry). -/
theorem w_nextWordFactsR_mk :
    ∃ (inv : InventoryWitnesses) (u : State) (b0 b1 b2 b3 : BitVec 8),
      (∃ (c : Cfg) (acc : AccessDescriptor), ifetchAcc u = some acc ∧
        InScope u u.regs._PC acc c ∧ c.oaBits < 56 ∧
        (translate c (memOf u) fetchAccess u.regs._PC).residuals = [] ∧
        ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
          ∀ i < 4, isMMIO (pa + i) = false ∧
            ((applyUpdate c.ee u.mem up).get? (pa + i)).isSome) ∧
      u.regs._PC.toNat % 4 = 0 ∧
      (∀ x, fetchWord? u u.regs._PC = some x → x = codeWord b0 b1 b2 b3) ∧
      (∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧ (inv k).isSome) ∧
      LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false ∧
      ImpDefSysWord (codeWord b0 b1 b2 b3) = false ∧
      EsbWord (codeWord b0 b1 b2 b3) = false ∧
      WordOK357S (codeWord b0 b1 b2 b3) ∧
      (∀ f0 f, classifyForm (codeWord b0 b1 b2 b3) = some f0 →
        classifyFormAbove f0.seeIndex (codeWord b0 b1 b2 b3) = some f → (inv f).isSome) := by
  obtain ⟨⟨a, b, c, d, e, f, g, h, i⟩, -⟩ := nwfR_of next0
  exact ⟨_, _, _, _, _, _, a, b, c, d, e, f, g, h, i⟩

/-- D2049 joint witness of: S3RebuildR.fetch_alts_cases (the CT0 entry's fetch translation). -/
theorem w_fetch_alts_cases :
    ∃ (c : Cfg) (m : PhysMem) (va : BitVec 64),
      (translate c m fetchAccess va).residuals = [] := by
  obtain ⟨_, c, _, _, _, _, _, _, hres, _, _⟩ := nwfR_of next0
  exact ⟨c, _, _, hres⟩

/-- D2049 joint witness of: S3RebuildR.okResult_alts (the CT0 entry's fetch translation). -/
theorem w_okResult_alts :
    ∃ (r : Result) (pa : Nat) (up : Option LeafUpdate), okResult r = some (pa, up) := by
  obtain ⟨_, _, _, pa, up, _, _, hok, _, _, _⟩ := nwfR_of next0
  exact ⟨_, pa, up, hok⟩

/-- D2049 joint witness of: S3RebuildR.wordPrem_of_reads (the CT0 entry: its one successful
fetch alternative reads word 0, whose static facts are `next0`'s). -/
theorem w_wordPrem_of_reads :
    ∃ (canon inv : InventoryWitnesses) (u : State) (c : Cfg) (acc : AccessDescriptor)
      (b0 b1 b2 b3 : BitVec 8),
      (∀ alt ∈ (translate c (memOf u) (accessOf acc true) u.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          readWordLE (applyUpdate c.ee u.mem alt.update) pa = codeWord b0 b1 b2 b3) ∧
      (∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧ (inv k).isSome) ∧
      LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false ∧
      ImpDefSysWord (codeWord b0 b1 b2 b3) = false ∧
      EsbWord (codeWord b0 b1 b2 b3) = false ∧
      WordOK357S (codeWord b0 b1 b2 b3) ∧
      (featureAt u.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w) := by
  obtain ⟨_, c, acc, _, _, _, _, _, _, _, hrd⟩ := nwfR_of next0
  exact ⟨IsaWitness.Release.Export.FormInventory.fullInventory, _, _, c, acc, _, _, _, _, hrd,
    next0.hcls, next0.hldxp, next0.himp, next0.hesb, next0.h357,
    fun h => absurd h (by rw [ls64_s0]; decide), fun _ _ h => h⟩

/-- D2049 joint witness of: S3RebuildR.s3RebuildR (the two-word CT0 line's real LDP user cycle,
`SvebKit14.w_s3Rebuild`; word 1's facts as `NextWordFactsR`). -/
theorem w_s3RebuildR : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t : State) (c : Cfg) (acc : AccessDescriptor) (w : BitVec 32)
      (sF : State) (b0 b1 b2 b3 : BitVec 8),
      Start real inv s c acc w sF ∧
      FormAvoidsOkPL (@IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT)
        IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall inv
        IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid w ∧
      UserCycle real inv s t ∧ DataMemoryBacked (seeReset t) ∧
      NextWordFactsR inv (seeReset t) b0 b1 b2 b3 := by
  intro real _ _
  obtain ⟨inv, s, t, c, acc, w, sF, b0, b1, b2, b3, B, hav, hcyc, hdb, N⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit14.w_s3Rebuild (real := real)
  exact ⟨inv, s, t, c, acc, w, sF, b0, b1, b2, b3, B, hav, hcyc, hdb, (nwfR_of N).1⟩

end Closed

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit28
