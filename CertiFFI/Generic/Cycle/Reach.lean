/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Cycle.Locs
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
public import IsaWitness.Cycle.Proof.S3V2.PartMid
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchRegs
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.Cycle.Proof.SveV1.C.Mid
/-!
# The reach phase keeps the configuration locations (M1a P2, Doug D1706)

From a cycle-start state `s` to the pre-decode state `sX`, the registers change by
`prefixRegFn` (draws to the fetch address), `fetchRegs` (the fetch) and `userMid` (restore frame
`userMidFp`). Each writes a fixed footprint, so every location disjoint from the three footprints
agrees between `s` and `sX`. The register functions and footprints are IsaWitness's
(`Cycle/Proof/S3V2/PartMid.lean`, `Arch/Interface/Defs/Fetch/FetchRegs.lean`,
`Step/Interface/S3ExecChain.lean`); `prefixFp` and its frame lemma are private there
(`PartMid.lean:48,56`), so they are restated here.
-/
@[expose] public section
namespace CertiFFI.Generic.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2 (prefixRegFn)
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

/-- `Agree` on one location, from a restore equation over a footprint disjoint from it. -/
theorem agree_of_restore {fp : Footprint} {a b : Regs} (hr : Footprint.restore fp a b = a) {l : Loc}
    (h : ∀ w ∈ fp, w.overlaps l = false) : Agree [l] a b := by
  have h1 : Agree [l] b (Footprint.restore fp a b) := agree_restore fp b h
  rw [hr] at h1
  have h2 : UserView.LocAlg.AgreeAt l b a := h1 l (List.mem_singleton_self l)
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact UserView.LocAlg.agreeAt_symm h2

theorem agree_of_singletons {ls : List Loc} {a b : Regs} (h : ∀ l ∈ ls, Agree [l] a b) :
    Agree ls a b :=
  fun l hl => h l hl l (List.mem_singleton_self l)

/-- `prefixRegFn`'s footprint (restated from the private `PartMid.prefixFp`). -/
def prefixFp : Footprint := [.bBitVec_32 ._EDSCR, .field .ShouldAdvanceIT, .field .ShouldAdvanceSS]

/-- Restated from the private `PartMid.prefixFp_frames` (same proof). -/
theorem prefixFp_frames : Footprint.Frames prefixFp prefixRegFn := fun r => by
  simp only [prefixFp, prefixRegFn, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register._EDSCR, Regs.ref_BitVec_32]
  have h : (r.bank_BitVec_32.set ._EDSCR
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1)).set
      ._EDSCR (r.bank_BitVec_32 ._EDSCR) = r.bank_BitVec_32 := by
    funext k; simp only [RegMap.set]; by_cases hk : k = ._EDSCR <;> simp [hk]
  cases r; simp_all

/-- `fetchRegs`'s footprint. -/
def fetchFp : Footprint := [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible]

theorem fetchFp_restore (s : State) (va : BitVec 64) :
    Footprint.restore fetchFp s.regs (fetchRegs s va) = s.regs := by
  obtain ⟨⟨⟩⟩ := s
  simp [fetchFp, fetchRegs, Footprint.restore, Loc.copy, Register.InGuardedPage,
    Register.__InstructionStep, Register.BTypeCompatible]
  funext k
  simp only [RegMap.set]
  by_cases h1 : k = .__InstructionStep <;> by_cases h2 : k = .InGuardedPage <;> simp_all

/-- The reach phase keeps every location disjoint from the three footprints. -/
theorem reach_agree {ls : List Loc} {s s4 sF sX : State} (va : BitVec 64)
    (hdisj : ∀ l ∈ ls, ∀ w ∈ prefixFp ++ fetchFp ++ userMidFp, w.overlaps l = false)
    (h4 : s4.regs = prefixRegFn s.regs) (hF : sF.regs = fetchRegs s4 va)
    (hX : Footprint.restore userMidFp sF.regs sX.regs = sF.regs) :
    Agree ls s.regs sX.regs := by
  refine agree_of_singletons fun l hl => ?_
  have d := hdisj l hl
  have a1 : Agree [l] s.regs s4.regs := by
    rw [h4]; exact agree_of_restore (prefixFp_frames s.regs) (fun w hw => d w (by simp [hw]))
  have a2 : Agree [l] s4.regs sF.regs := by
    rw [hF]; exact agree_of_restore (fetchFp_restore s4 va) (fun w hw => d w (by simp [hw]))
  have a3 : Agree [l] sF.regs sX.regs := agree_of_restore hX (fun w hw => d w (by simp [hw]))
  exact agree_trans (agree_trans a1 a2) a3

section Run
variable [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- **P2.** A real run from a cycle-start state to the pre-decode state keeps every location
disjoint from the reach footprints. The register equations are IsaWitness's public `fetchInstrOk`
(`Cycle/Proof/SveV1/C/Mid.lean:129`) and `S3ExecChain.Facts.userMid_step`. -/
theorem reachExec_agree {ls : List Loc}
    (hdisj : ∀ l ∈ ls, ∀ w ∈ prefixFp ++ fetchFp ++ userMidFp, w.overlaps l = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : IsaWitness.Std.SveV1.FetchHyp s c acc) (hR : Cycle.ReachExec s sF sX drawn w) :
    Agree ls s.regs sX.regs := by
  obtain ⟨s4, hRF, hF, hMid⟩ := hR
  obtain ⟨hRegsF, hCF, _, hregs4, _⟩ := IsaWitness.Std.SveV1.fetchInstrOk fa.singleAlt hS4 H hRF hF
  obtain ⟨sX', hmid', _, _, _, _, _, hrest⟩ := hEC.userMid_step sF .__A64 w hCF
  have e : sX' = sX := (EStateM.Result.ok.inj (hmid'.symm.trans hMid)).2
  subst e
  exact reach_agree _ hdisj hregs4 hRegsF hrest

end Run

end CertiFFI.Generic.Cycle
end
