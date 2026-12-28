/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCycleFetchS0
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK

/-!
# `Release.TwoRun.CycleFetchP`: the fetched instruction step at a `CyclePubOK` public set

`instructionExecute_spair_fetchedW_nuP`: `instructionExecute_spair_fetchedW_nu₀` (ct-m3) with
* the public set any `CyclePubOK` list, not `cyclePubE` itself (a card's public set drops secret
  general-purpose registers, `cyclePubOK_filterE`);
* a label change at the decode: the decode pairs `S → E` (`hdec`), the retired event and the end of
  the step run at `E`, which is `CyclePubOK` too; errors stay at `S` (`S.Le E`).

The start label is `⟨S.lab, q₀⟩` (`FetchReady` before the fetch only), as in `nu₀`. The proof is
`nu₀`'s, with the `CyclePubOK` fields in place of `cyclePubE_joint`; `nu₀` is its instance at
`E = S`, `cyclePubE` (`instructionExecute_spair_fetchedW_nu₀_of_P`). Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun (UndefLike caughtBlock instructionExecute_spairAt_nu sFetchPairAt_weak₀)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- The fetched instruction step from `⟨S.lab, q₀⟩` to `E`, public sets `CyclePubOK`. -/
theorem instructionExecute_spair_fetchedW_nuP [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {S E : SLab} {q₀ : State → Prop} (hok : CyclePubOK S.lab.pub) (hokE : CyclePubOK E.lab.pub)
    (hSE : S.Le E) (hS₀ : ∀ s, q₀ s → S.sinv s)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- before the fetch, at the start label
    (hsinvP₀ : ∀ s, q₀ s → q₀ (setReg pipeReg () s))
    (hsinvA₀ : ∀ s, q₀ s → q₀ { s with regs := fetchAddrSet s.regs })
    -- the fetch
    (hwregs : ∀ s₁ s₂, SLow ⟨S.lab, q₀⟩ s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, q₀ s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    -- no SEE / UNDEFINED / UNPREDICTABLE error from the caught block (single run)
    (hund : ∀ t e r, S.sinv t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
    -- the quiet PMU/SPE draws
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    (hpmuR : QuietChoicePair E (PMUEvent PMU_EVENT_INST_RETIRED))
    -- the decode, `S → E`
    (hdec : ∀ f, P f → SPairM eraseValue S S E Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    -- frames before the decode, at `S`
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hinvR : ∀ w r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ w (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c))
    -- after the decode, at `E`
    (hoffE : ∀ s, E.sinv s → Debug.Off s) (huserE : ∀ s, E.sinv s → Debug.UserCtx s)
    (hinvQE : ∀ r r', E.lab.inv r → Footprint.restore CycleAmbient r r' = r → E.lab.inv r')
    (hready : ∀ s, E.sinv s → StepInt.CycleEpilogueReady s)
    (hinvE : ∀ r, E.lab.inv r → E.lab.inv (endCoreFn r))
    (hsinvE : ∀ s t : State, E.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      E.sinv t) :
    SPairM eraseValue ⟨S.lab, q₀⟩ S E Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  have hF := sFetchPairAt_weak₀ hok.pc hwregs hfetchR hinvF hsinvF
  have hpre : SPairM eraseValue ⟨S.lab, q₀⟩ S ⟨S.lab, q₀⟩ Eq userPrefix userPrefix :=
    userPrefix_spair (S := ⟨S.lab, q₀⟩) (fun s h => hz s (hS₀ s h)) hok.no hinvP hsinvP₀
  have hfa : SPairM eraseValue ⟨S.lab, q₀⟩ S ⟨S.lab, q₀⟩ Eq userFetchAddr userFetchAddr :=
    userFetchAddr_spair (S := ⟨S.lab, q₀⟩) (fun s h => ha64 s (hS₀ s h)) hok.pc hok.fpA
      hinvA hsinvA₀
  refine instructionExecute_spairAt_nu (S1 := ⟨S.lab, q₀⟩) (SLab.Le.refl S) hSE hpre
    (fetchAt_spair (fun s h => ha64 s (hS₀ s h)) hfa hF (fun u t f h => hP u t f (hS₀ u h)))
    ?_ hdec (retired_spair hoffE huserE hokE.amb hinvQE hpmuR)
    (fun t e r h => hund t e r (hS₀ t h)) ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hok.amb hinvQ hpmuS hspe hok.cond hok.rest (hinvR w)
      hinvC (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hokE.reads hokE.fpE hinvE hokE.en hokE.ss hsinvE

/-- Sanity (D2049): `instructionExecute_spair_fetchedW_nu₀` (ct-m3) is the case `E = S`,
`S.lab.pub = cyclePubE` of `nuP`, with the same premises. -/
theorem instructionExecute_spair_fetchedW_nu₀_of_P [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    {S : SLab} {q₀ : State → Prop} (hS : S.lab.pub = cyclePubE)
    (hS₀ : ∀ s, q₀ s → S.sinv s)
    {P : __InstrEnc × BitVec 32 → Prop} (hPa : ∀ f, P f → f.1 = .__A64)
    -- before the fetch, at the start label
    (hsinvP₀ : ∀ s, q₀ s → q₀ (setReg pipeReg () s))
    (hsinvA₀ : ∀ s, q₀ s → q₀ { s with regs := fetchAddrSet s.regs })
    -- the fetch
    (hwregs : ∀ s₁ s₂, SLow ⟨S.lab, q₀⟩ s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetchR : ∀ s, q₀ s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    (hP : ∀ u t f, S.sinv u →
      (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t → P f)
    (hund : ∀ t e r, S.sinv t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
    -- OPEN
    (hpmuS : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hpmuR : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    (hdec : ∀ f, P f → SPairM eraseValue S S S Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1)
    (hinvA : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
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
    SPairM eraseValue ⟨S.lab, q₀⟩ S S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by

  have hok : CyclePubOK S.lab.pub := hS ▸ cyclePubOK_cyclePubE
  exact instructionExecute_spair_fetchedW_nuP hok hok (SLab.Le.refl S) hS₀ hPa hsinvP₀ hsinvA₀
    hwregs hfetchR hinvF hsinvF hP hund hpmuS hspe hpmuR hdec hz hinvP ha64 hinvA hemu hoff huser
    hinvQ hinvR hinvC hsinvM hoff huser hinvQ hready hinvE hsinvE

end CertiFFI.Card.Rules.Release.TwoRun
