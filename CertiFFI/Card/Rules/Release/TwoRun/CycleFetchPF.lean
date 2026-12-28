/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchP

/-!
# `Release.TwoRun.CycleFetchPF`: the fetched instruction step with a fetch label (D2122 T6)

`instructionExecute_spair_fetchedW_nuPF`: `instructionExecute_spair_fetchedW_nuP` with the part
before the decode (prefix, fetch address, fetch, `userMid`) at a label `F` with `F.Le S`, the decode
`S → E` as in `nuP`, errors at `S`. A card's decode label `S` carries the decode's invariant
(`NoBti`), which the fetch's register writes (`BTypeCompatible := false`, `InGuardedPage`) need
not keep; `F` may carry a stronger one that they do keep (`PSTATE.BTYPE = 0`). `nuP` is its case
`F = S` up to `hP`, which `nuPF` takes at the start predicate `q₀` (the state the fetch runs
from), a weaker premise than `nuP`'s at `S.sinv`; likewise `hund`. Not a CT0 claim.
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

/-- The fetched instruction step from `⟨F.lab, q₀⟩` to `E`: before the decode at `F`, the decode
`S → E`, errors at `S`. -/
theorem instructionExecute_spair_fetchedW_nuPF [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    -- no SEE / UNDEFINED / UNPREDICTABLE error from the caught block (single run)
    (hund : ∀ t e r, q₀ t → caughtBlock real t = .error (.User e) r → ¬ UndefLike e)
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
  have hF := sFetchPairAt_weak₀ hok.pc hwregs hfetchR hinvF hsinvF
  have hpre : SPairM eraseValue ⟨F.lab, q₀⟩ S ⟨F.lab, q₀⟩ Eq userPrefix userPrefix :=
    userPrefix_spair (S := ⟨F.lab, q₀⟩) (fun s h => hz s (hS₀ s h)) hok.no hinvP hsinvP₀
  have hfa : SPairM eraseValue ⟨F.lab, q₀⟩ F ⟨F.lab, q₀⟩ Eq userFetchAddr userFetchAddr :=
    userFetchAddr_spair (S := ⟨F.lab, q₀⟩) (fun s h => ha64 s (hS₀ s h)) hok.pc hok.fpA
      hinvA hsinvA₀
  have hff := fetchAt_spair (fun s h => ha64 s (hS₀ s h)) hfa hF hP
  refine instructionExecute_spairAt_nu (S1 := ⟨F.lab, q₀⟩) (S2 := F) (S3 := F) (Se := S)
    (SLab.Le.refl S) hSE hpre
    (SPairM.mono (SLab.Le.refl _) hFS (SLab.Le.refl _) (fun _ _ h => h) hff)
    ?_ (fun f hf => SPairM.mono hFS (SLab.Le.refl _) (SLab.Le.refl _) (fun _ _ h => h) (hdec f hf))
    (retired_spair hoffE huserE hokE.amb hinvQE hpmuR)
    hund ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hok.amb hinvQ hpmuS hspe hok.cond hok.rest (hinvR w)
      hinvC (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hokE.reads hokE.fpE hinvE hokE.en hokE.ss hsinvE

end CertiFFI.Card.Rules.Release.TwoRun
