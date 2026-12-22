/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleProof
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleBody
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchAt
public import CertiFFI.Card.Rules.Release.TwoRun.CycleInstrNoUndefDefs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair

/-!
# `Release.TwoRun.CycleInstrNoUndef`: the instruction step without `hexc` (CT0 O7)

`hexc` (`AArch64_UndefinedFault` pairs at label `S`) is false at a card scope: the fault always
takes the exception (EL1, the vector PC), so its error state is outside an EL0 card scope. The
cycle reaches it only when the caught block raises an `SEE` / `UNDEFINED` / `UNPREDICTABLE` error
(`UndefLike`). Here that is excluded by a single-run premise instead (`hund`: from an `S.sinv`
state the caught block raises no `UndefLike` error), so the handler only returns or rethrows.
* `SPairAt.tryCatch_q`: `SPairAt.tryCatch` with the handler asked only at the errors `Q` the first
  run's body can raise.
* `execHandler_spair_nu`: `execHandler` pairs at a non-`UndefLike` error (no premise).
* `instructionExecute_spair_fetchedW_nu`: `instructionExecute_spair_fetched` with `hexc` replaced
  by `hund` and launch-1's weak fetch (`hwregs`, `WalkRegsEq`) in place of `huregs`.
Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Leak (eraseValue)
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

/-- `SPairAt.tryCatch` with the handler asked only at errors `Q` the first run can raise. -/
theorem SPairAt.tryCatch_q {er : Event → Event} {α β : Type} {Se Se₂ S' : SLab}
    {V : α → β → Prop} {m : SailM α} {m' : SailM β} {h : exception → SailM α}
    {h' : exception → SailM β} {s s' : State} (Q : exception → Prop) (hle : Se.Le Se₂)
    (hm : SPairAt er Se S' V m m' s s')
    (hA : ∀ e t, m s = .error (.User e) t → Q e)
    (hh : ∀ e t t', Q e → SLow Se t t' → SPairAt er Se₂ S' V (h e) (h' e) t t') :
    SPairAt er Se₂ S' V (sailTryCatch m h) (sailTryCatch m' h') s s' := by
  unfold SPairAt at hm ⊢
  show SResRel er Se₂ S' V s s' (EStateM.tryCatch m _ s) (EStateM.tryCatch m' _ s')
  simp only [EStateM.tryCatch]
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm
    | error e t' => rw [h₁, h₂] at hm; exact hm.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm.elim
    | error e' t' =>
      rw [h₁, h₂] at hm
      obtain ⟨rfl, ho, hl⟩ := hm
      cases e with
      | User u => exact SResRel.prefix ho (hh u _ _ (hA u t h₁) hl)
      | _ => exact ⟨rfl, ho, hle _ _ hl⟩

/-- `execHandler` pairs with itself at a non-`UndefLike` error: it returns (a taken exception)
or rethrows. -/
theorem execHandler_spair_nu {er : Event → Event} {Se Se₂ S' : SLab}
    (enc : __InstrEnc) (w : BitVec 32) (e : exception) (hu : ¬ UndefLike e)
    (hle : Se.Le Se₂) (hleS : Se.Le S') :
    SPairM er Se Se₂ S' Eq (execHandler enc w e) (execHandler enc w e) := by
  intro s s' hs
  unfold SPairAt execHandler
  have hc : ((IsSEE e || IsUNDEFINED e) || IsUNPREDICTABLE e) = false := by
    unfold UndefLike at hu; simpa using hu
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  by_cases ht : IsExceptionTaken e = true
  · simp only [ht, ↓reduceIte]
    exact ⟨rfl, SameObs.nil rfl rfl, hleS _ _ hs⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, SameObs.nil rfl rfl, hle _ _ hs⟩

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `instructionExecute_spairAt` with the handler asked only at non-`UndefLike` errors, given that
the caught block raises none from an `S1.sinv` state (`hund`). -/
theorem instructionExecute_spairAt_nu {S S1 S2 S3 S4 S5 S' Se E : SLab}
    {P : __InstrEnc × BitVec 32 → Prop} (hle : Se.Le E) (hleE : Se.Le S5)
    (hpre : SPairM er S E S1 Eq userPrefix userPrefix)
    (hff : SPairM er S1 Se S2 (fun a b => a = b ∧ P a)
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)))
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))))
    (hmid : ∀ f, P f → SPairM er S2 Se S3 Eq (userMid f.1 f.2) (userMid f.1 f.2))
    (hdec : ∀ f, P f → SPairM er S3 Se S4 Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hret : SPairM er S4 Se S5 Eq (PMUEvent PMU_EVENT_INST_RETIRED)
      (PMUEvent PMU_EVENT_INST_RETIRED))
    (hund : ∀ t e r, S1.sinv t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
    (hend : SPairM er S5 E S' Eq userEnd userEnd) :
    SPairM er S E S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  rw [userStep real, stepInt_userPrefix, stepInt_userFetchAddr, stepInt_userMid,
    stepInt_execHandler, stepInt_userEnd]
  intro s s' hs
  refine SPairAt.bind (hpre s s' hs) (fun d d' t t' hd ht => ?_)
  subst hd
  refine SPairAt.bind (V := Eq) (SPairAt.tryCatch_q (fun e => ¬ UndefLike e) hle ?_
    (fun e r hr => hund t e r ht.2.1 hr)
    (fun e u u' hu hl => execHandler_spair_nu d.1 d.2 e hu hle hleE u u' hl))
    (fun _ _ u u' _ hu => hend u u' hu)
  refine SPairAt.of_assoc (SPairAt.bind (hff t t' ht) (fun f f' v v' hf hv => ?_))
  obtain ⟨rfl, hP⟩ := hf
  refine SPairAt.bind (hmid f hP v v' hv) (fun _ _ w w' _ hw => ?_)
  refine SPairAt.bind (hdec f hP w w' hw) (fun _ _ x x' _ hx => ?_)
  exact hret x x' hx

/-- `instructionExecute_spair_fetchAt` with `hexc` replaced by `hund`. -/
theorem instructionExecute_spair_fetchAt_nu [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {S : SLab} (hS : S.lab.pub = cyclePubE)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    (hF : SFetchPairAt er S S S (fun _ => True))
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    (hund : ∀ t e r, S.sinv t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    (hdec : ∀ f, P f → SPairM er S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    SPairM er S S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  obtain ⟨hno, hfpA, hamb, hcond, hrest, -, hfpE, hreads, hen, hss, -⟩ := cyclePubE_joint
  rw [← hS] at hno hfpA hamb hcond hrest hfpE hreads hen hss
  refine instructionExecute_spairAt_nu (SLab.Le.refl S) (SLab.Le.refl S)
    (userPrefix_spair hz hno hinvP hsinvP)
    (fetchAt_spair ha64 (userFetchAddr_spair ha64 (hS ▸ cyclePubE_pc) hfpA hinvA hsinvA) hF hP)
    ?_ hdec (retired_spair hoff huser hamb hinvQ hpmuR) hund ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hamb hinvQ hpmuS hspe hcond hrest (hinvR w) hinvC
      (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hreads hfpE hinvE hen hss hsinvE

/-- **O7**: `instructionExecute_spair_fetched` (observation `eraseValue`) with `hexc` replaced by
`hund` (no `UndefLike` error from the caught block) and launch-1's weak fetch discharge
(`hwregs`: related states have equal walk registers) in place of `huregs`. -/
theorem instructionExecute_spair_fetchedW_nu [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {S : SLab} (hS : S.lab.pub = cyclePubE)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- the fetch (launch-1's weak discharge premises)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, S.sinv s → IsaWitness.Release.TwoRun.FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- no SEE / UNDEFINED / UNPREDICTABLE error from the caught block (single run)
    (hund : ∀ t e r, S.sinv t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
    -- OPEN
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    -- the decode step (per-form rules)
    (hdec : ∀ f, P f → SPairM eraseValue S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- side conditions of the other steps
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvA : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    SPairM eraseValue S S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) :=
  instructionExecute_spair_fetchAt_nu hS hPa
    (sFetchPairAt_cyclePubE_ok_weak hS hwregs hfetchR hinvF hsinvF)
    hP hund hpmuS hpmuR hspe hdec hz hinvP hsinvP ha64 hinvA hsinvA hemu hoff huser hinvQ hinvR
    hinvC hsinvM hready hinvE hsinvE

end CertiFFI.Card.Rules.Release.TwoRun
