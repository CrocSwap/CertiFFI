/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPFok
public import IsaWitness.ModelIface.Step.Export.TryCatchOk

/-!
# `Release.TwoRun.BodyOk`: a normal run of the user body, and `hnsR` (D2122 T6 (2e))

* `caughtBlock_ok_end`: `caughtBlock_ok` that also carries a property of the final state from the
  retired PMU event's normal run.
* `userBody_ok`: the prefix, then a caught block with a normal run (`TryCatchOk`: the handler is not
  entered), then `userEnd`'s normal run, give a normal run of `userBody`.
* `bodyNS_of_ok`: a normal run of `userBody` from a state with `BttNotReset` rules out every error
  of `resetCheck; userBody` there: the `hnsR` premise of `topLevel_spair_nsR` / `ct0V_chain_RE`.
* `bodyNS_nuPFok`: that normal run from `nuPFok`'s own premises (and `BttNotReset` at `q₀`), at
  every `q₀` state. Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak CertiFFI.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.Std.Cycle (resetCheck)
set_option autoImplicit false

section
variable {er : Event → Event} {real : Type} [SailReal real]

theorem caughtBlock_ok_end {S1 S2 S3 S4 Se : SLab} {Q : State → Prop}
    {P : __InstrEnc × BitVec 32 → Prop}
    (hff : SPairM er S1 Se S2 (fun a b => a = b ∧ P a)
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)))
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))))
    (hmid : ∀ f, P f → SPairM er S2 Se S3 Eq (userMid f.1 f.2) (userMid f.1 f.2))
    (hdec : ∀ f, P f → SPairM er S3 Se S4 Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (okff : ∀ t, SLow S1 t t → ∃ f u,
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) t =
        .ok f u)
    (okmid : ∀ f u, P f → SLow S2 u u → ∃ u', userMid f.1 f.2 u = .ok () u')
    (okdec : ∀ f u, P f → SLow S3 u u → ∃ u',
      (__DecodeExecute (real := real) f.1 f.2 : SailM Unit) u = .ok () u')
    (okret : ∀ u, SLow S4 u u → ∃ u',
      (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) u = .ok () u' ∧ Q u')
    {t : State} (ht : SLow S1 t t) : ∃ r, caughtBlock real t = .ok () r ∧ Q r := by
  obtain ⟨f, u1, h1⟩ := okff t ht
  obtain ⟨⟨-, hP⟩, hu1⟩ := spairM_diag_slow hff ht h1
  obtain ⟨u2, h2⟩ := okmid f u1 hP hu1
  obtain ⟨-, hu2⟩ := spairM_diag_slow (hmid f hP) hu1 h2
  obtain ⟨u3, h3⟩ := okdec f u2 hP hu2
  obtain ⟨-, hu3⟩ := spairM_diag_slow (hdec f hP) hu2 h3
  obtain ⟨u4, h4, hQ⟩ := okret u3 hu3
  refine ⟨u4, ?_, hQ⟩
  have e : caughtBlock real t =
      ((userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) >>=
        fun d => userMid d.1 d.2 >>= fun _ => __DecodeExecute (real := real) d.1 d.2 >>= fun _ =>
          PMUEvent PMU_EVENT_INST_RETIRED) t := by
    unfold caughtBlock
    simp only [bind, EStateM.bind]
    cases userFetchAddr t <;> rfl
  rw [e]
  simp only [bind, EStateM.bind] at h1 ⊢
  rw [h1]
  simp only [h2, h3, h4]

end

variable {real : Type} [SailReal real]

/-- A normal run of `userBody`: the prefix, the caught block, `userEnd`. -/
theorem userBody_ok [IsaWitness.ModelIface.Arch.S3Fetch.Facts] {u r r' : State}
    (hz : EdesrZero u.regs) (hcb : caughtBlock real (setReg pipeReg () u) = .ok () r)
    (hend : userEnd r = .ok () r') : (userBody (real := real) : SailM Unit) u = .ok () r' := by
  unfold caughtBlock at hcb
  simp only [bind] at hcb
  unfold userBody
  simp only [bind, EStateM.bind, userPrefix_run u hz]
  rw [IsaWitness.ModelIface.Step.TryCatchOk.sailTryCatch_of_ok hcb]
  exact hend

/-- **`hnsR` from a normal run of the user body.** -/
theorem bodyNS_of_ok {u r' : State} (hbtt : BttNotReset u.regs)
    (hb : (userBody (real := real) : SailM Unit) u = .ok () r') (i : Bool) (r : State) :
    (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
      .error (.User (.Error_SError i)) r := by
  simp only [bind, EStateM.bind, resetCheck_run u hbtt, hb]
  intro h
  cases h

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **`hnsR` at every `q₀` state from `nuPFok`'s premises** (with `BttNotReset` at `q₀`). -/
theorem bodyNS_nuPFok [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    (hwregs : ∀ s₁ s₂, SLow ⟨F.lab, q₀⟩ s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, q₀ s → FetchReady F.lab.pubMem s)
    (hinvF : ∀ r gp, F.lab.inv r → F.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → F.sinv t)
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
  have hF := sFetchPairAt_weak₀ hok.pc hwregs hfetchR hinvF hsinvF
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
