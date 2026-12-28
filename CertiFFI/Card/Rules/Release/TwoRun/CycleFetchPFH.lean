/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCycleFetchPFH
public import CertiFFI.Card.Rules.Release.TwoRun.BodyOk
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE

/-!
# `Release.TwoRun.CycleFetchPFH`: the fetched instruction step from a fetch pair (D2122 T6 (3))

* `sFetchPairAt_walkPairHDE₀` / `sFetchPairAt_weakHDE₀`: `CycleFetchPairHDE`'s `WalkRegsEqHDE`
  fetch pair from start states `⟨S.lab, q₀⟩` to `S` (as `CycleFetchS0` for `WalkRegsEq`).
* `instructionExecute_spair_fetchedW_nuPFH`, `instructionExecute_spair_fetchedW_nuPFokH`,
  `bodyNS_nuPFokH`: `nuPF`, `nuPFok`, `bodyNS_nuPFok` taking the fetch pair `hF` in place of
  its discharge premises, so a card whose labels give `WalkRegsEqHDE` (`_EDSCR` secret) uses
  `sFetchPairAt_weakHDE₀`.
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun (UndefLike bodyNS_of_ok caughtBlock caughtBlock_ok caughtBlock_ok_end hund_of_ok instructionExecute_spair_fetchedW_nuPFH userBody_ok userMid_ok)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak CertiFFI.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.Std.Cycle (resetCheck)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `instructionExecute_spair_fetchedW_nuPFok` from the fetch pair `hF` itself. -/
theorem instructionExecute_spair_fetchedW_nuPFokH [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {F S E : SLab} {q₀ : State → Prop} (hok : CyclePubOK F.lab.pub)
    (hokE : CyclePubOK E.lab.pub)
    (hFS : F.Le S) (hSE : S.Le E) (hS₀ : ∀ s, q₀ s → F.sinv s)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- before the fetch, at the start label
    (hsinvP₀ : ∀ s, q₀ s → q₀ (setReg pipeReg () s))
    (hsinvA₀ : ∀ s, q₀ s → q₀ { s with regs := fetchAddrSet s.regs })
    -- the fetch
    (hF : SFetchPairAt eraseValue ⟨F.lab, q₀⟩ F F (fun _ => True))
    (hP : ∀ u t f, q₀ u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- normal runs of the fetch (from `q₀`) and of the decode (from `F`), in place of `hund`
    (hinv₀ : ∀ s, q₀ s → F.lab.inv s.regs)
    (okff : ∀ t, q₀ t → ∃ f u,
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) t =
        .ok f u)
    (okdec : ∀ f u, P f → F.sinv u → ∃ u',
      (__DecodeExecute (real := real) f.1 f.2 : SailM Unit) u = .ok () u')
    -- the quiet PMU/SPE draws
    (hpmuS : QuietChoicePair F (PMUEvent PMU_EVENT_INST_SPEC))
    (hspe : QuietChoicePair F (SPEPreExecution ()))
    (hpmuR : QuietChoicePair E (PMUEvent PMU_EVENT_INST_RETIRED))
    -- the decode, `S → E`
    (hdec : ∀ f, P f → SPairM eraseValue S S E Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- frames before the decode, at `F`
    (hz : ∀ s, F.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, F.lab.inv r → F.lab.inv (pipeReg.set () r))
    (ha64 : ∀ s, F.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, F.lab.inv r → F.lab.inv (fetchAddrSet r))
    (hemu : ∀ s, F.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, F.sinv s → Debug.Off s) (huser : ∀ s, F.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', F.lab.inv r → Footprint.restore CycleAmbient r r' = r → F.lab.inv r')
    (hinvR : ∀ w r, F.lab.inv r → F.lab.inv (midRest w r))
    (hinvC : ∀ r c, F.lab.inv r → F.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), F.sinv u → F.sinv (midState w u c))
    -- after the decode, at `E`
    (hoffE : ∀ s, E.sinv s → Debug.Off s) (huserE : ∀ s, E.sinv s → Debug.UserCtx s)
    (hinvQE : ∀ r r', E.lab.inv r → Footprint.restore CycleAmbient r r' = r → E.lab.inv r')
    (hready : ∀ s, E.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, E.lab.inv r → E.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, E.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      E.sinv t) :
    SPairM eraseValue ⟨F.lab, q₀⟩ S E Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  have hfa : SPairM eraseValue ⟨F.lab, q₀⟩ F ⟨F.lab, q₀⟩ Eq userFetchAddr userFetchAddr :=
    userFetchAddr_spair (S := ⟨F.lab, q₀⟩) (fun s h => ha64 s (hS₀ s h)) hok.pc hok.fpA
      hinvA hsinvA₀
  have hff := fetchAt_spair (fun s h => ha64 s (hS₀ s h)) hfa hF hP
  have hmid : ∀ f, P f → SPairM eraseValue F S F Eq (userMid f.1 f.2) (userMid f.1 f.2) := by
    rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hok.amb hinvQ hpmuS hspe hok.cond hok.rest (hinvR w)
      hinvC (hsinvM w)
  have hund : ∀ t e r, q₀ t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e :=
    fun t e r hq h => hund_of_ok (caughtBlock_ok (S1 := ⟨F.lab, q₀⟩) (S2 := F) (S3 := F) (S4 := E)
      (SPairM.mono (SLab.Le.refl _) hFS (SLab.Le.refl _) (fun _ _ h => h) hff) hmid
      (fun f hf => SPairM.mono hFS (SLab.Le.refl _) (SLab.Le.refl _) (fun _ _ h => h) (hdec f hf))
      (fun t ht => okff t ht.2.1)
      (fun f u hf hu => by
        obtain ⟨enc, w⟩ := f
        obtain rfl : enc = .__A64 := hPa _ hf
        exact userMid_ok w hemu hoff huser hpmuS (hsinvM w) hu)
      (fun f u hf hu => okdec f u hf hu.2.1)
      (fun u hu => by
        obtain ⟨u', h, -⟩ := IsaWitness.Std.Debug.Off.pmu_quiet u (hoffE u hu.2.1) (huserE u hu.2.1)
          PMU_EVENT_INST_RETIRED
        exact ⟨u', h⟩)
      (slow_refl (hinv₀ t hq) hq)) h
  exact instructionExecute_spair_fetchedW_nuPFH hok hokE hFS hSE hS₀ hPa hsinvP₀ hsinvA₀ hF
    hP hund hpmuS hspe hpmuR hdec hz hinvP ha64 hinvA hemu hoff huser hinvQ
    hinvR hinvC hsinvM hoffE huserE hinvQE hready hinvE hsinvE

/-- `bodyNS_nuPFok` from the fetch pair `hF` itself. -/
theorem bodyNS_nuPFokH [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {F S E : SLab} {q₀ : State → Prop} (hok : CyclePubOK F.lab.pub)
    (hFS : F.Le S) (hS₀ : ∀ s, q₀ s → F.sinv s)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- before the fetch, at the start label
    (hsinvP₀ : ∀ s, q₀ s → q₀ (setReg pipeReg () s))
    (hsinvA₀ : ∀ s, q₀ s → q₀ { s with regs := fetchAddrSet s.regs })
    -- the fetch
    (hF : SFetchPairAt eraseValue ⟨F.lab, q₀⟩ F F (fun _ => True))
    (hP : ∀ u t f, q₀ u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- normal runs of the fetch (from `q₀`) and of the decode (from `F`), in place of `hund`
    (hinv₀ : ∀ s, q₀ s → F.lab.inv s.regs)
    (okff : ∀ t, q₀ t → ∃ f u,
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) t =
        .ok f u)
    (okdec : ∀ f u, P f → F.sinv u → ∃ u',
      (__DecodeExecute (real := real) f.1 f.2 : SailM Unit) u = .ok () u')
    -- the quiet PMU/SPE draws
    (hpmuS : QuietChoicePair F (PMUEvent PMU_EVENT_INST_SPEC))
    (hspe : QuietChoicePair F (SPEPreExecution ()))
    (hpmuR : QuietChoicePair E (PMUEvent PMU_EVENT_INST_RETIRED))
    -- the decode, `S → E`
    (hdec : ∀ f, P f → SPairM eraseValue S S E Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- frames before the decode, at `F`
    (hz : ∀ s, F.sinv s → EdesrZero s.regs)
    (ha64 : ∀ s, F.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, F.lab.inv r → F.lab.inv (fetchAddrSet r))
    (hemu : ∀ s, F.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, F.sinv s → Debug.Off s) (huser : ∀ s, F.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', F.lab.inv r → Footprint.restore CycleAmbient r r' = r → F.lab.inv r')
    (hinvR : ∀ w r, F.lab.inv r → F.lab.inv (midRest w r))
    (hinvC : ∀ r c, F.lab.inv r → F.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), F.sinv u → F.sinv (midState w u c))
    -- after the decode, at `E`
    (hoffE : ∀ s, E.sinv s → Debug.Off s) (huserE : ∀ s, E.sinv s → Debug.UserCtx s)
    (hready : ∀ s, E.sinv s → StepInt.CycleEpilogueReady s)
    (hbtt₀ : ∀ s, q₀ s → BttNotReset s.regs) {u : State} (hq : q₀ u) (i : Bool) (r : State) :
    (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
      .error (.User (.Error_SError i)) r := by
  have hfa : SPairM eraseValue ⟨F.lab, q₀⟩ F ⟨F.lab, q₀⟩ Eq userFetchAddr userFetchAddr :=
    userFetchAddr_spair (S := ⟨F.lab, q₀⟩) (fun s h => ha64 s (hS₀ s h)) hok.pc hok.fpA
      hinvA hsinvA₀
  have hff := fetchAt_spair (fun s h => ha64 s (hS₀ s h)) hfa hF hP
  have hmid : ∀ f, P f → SPairM eraseValue F S F Eq (userMid f.1 f.2) (userMid f.1 f.2) := by
    rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hok.amb hinvQ hpmuS hspe hok.cond hok.rest (hinvR w)
      hinvC (hsinvM w)
  have hq1 := hsinvP₀ u hq
  obtain ⟨r1, hcb, hE⟩ := caughtBlock_ok_end (S1 := ⟨F.lab, q₀⟩) (S2 := F) (S3 := F) (S4 := E)
    (Q := E.sinv)
    (SPairM.mono (SLab.Le.refl _) hFS (SLab.Le.refl _) (fun _ _ h => h) hff) hmid
    (fun f hf => SPairM.mono hFS (SLab.Le.refl _) (SLab.Le.refl _) (fun _ _ h => h) (hdec f hf))
    (fun t ht => okff t ht.2.1)
    (fun f u hf hu => by
      obtain ⟨enc, w⟩ := f
      obtain rfl : enc = .__A64 := hPa _ hf
      exact userMid_ok w hemu hoff huser hpmuS (hsinvM w) hu)
    (fun f u hf hu => okdec f u hf hu.2.1)
    (fun u hu => by
      obtain ⟨u', h, -⟩ := IsaWitness.Std.Debug.Off.pmu_quiet u (hoffE u hu.2.1) (huserE u hu.2.1)
        PMU_EVENT_INST_RETIRED
      exact ⟨u', h, (hpmuR u u u' u' () () hu h h).2.1⟩)
    (slow_refl (hinv₀ _ hq1) hq1)
  obtain ⟨r', hend, -, -⟩ := userEnd_run r1 (hready r1 hE)
  exact bodyNS_of_ok (hbtt₀ u hq) (userBody_ok (hz u (hS₀ u hq)) hcb hend) i r

end CertiFFI.Card.Rules.Release.TwoRun
