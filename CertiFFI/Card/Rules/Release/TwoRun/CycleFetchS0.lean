/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import CertiFFI.Grades.Interface.Observer
public import CertiFFI.Card.Rules.Release.TwoRun.CycleInstrNoUndef

/-!
# `Release.TwoRun.CycleFetchS0`: the fetched instruction step with `FetchReady` at the start only

For a card whose step invariant `S.sinv` does not survive the fetch's own draw (site 769), only a
start label `S₀ = ⟨S.lab, q₀⟩` with `q₀ → FetchReady` is asked to hold before the fetch:
* `sFetchPairAt_walkPair₀` / `sFetchPairAt_weak₀`: `CycleFetchPair.sFetchPairAt_walkPair` /
  `sFetchPairAt_discharged_ok_weak` from `S₀` states to `S` states (`hfetch` at `q₀` only;
  `hsinvF` from `q₀` states to `S.sinv`).
* `instructionExecute_spair_fetchedW_nu₀`: `instructionExecute_spair_fetchedW_nu` from `S₀` to `S`.
  The prefix and the fetch address run at `S₀` (`hsinvP₀`, `hsinvA₀`), the fetch moves to `S`, and
  everything after the fetch is at `S` with the original premises.
Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak CertiFFI.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option autoImplicit false

theorem sFetchPairAt_walkPair₀ {S : SLab} {q₀ : State → Prop}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hfetch : ∀ s, q₀ s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    {s₁ s₂ : State} (hs : SLow ⟨S.lab, q₀⟩ s₁ s₂)
    (hwregs : WalkCongr.WalkRegsEq s₁.regs s₂.regs) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      SLow S t₁ t₂ ∧ WalkCongr.WalkRegsEq t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hpcEq : s₁.regs._PC = s₂.regs._PC := by
    have h := congrArg Regs._PC (hs.1.regs (Loc.field ._PC) hpcPub)
    simpa [Loc.copy] using h
  have hf₁ := hfetch s₁ hs.2.1
  have hf₂ := hfetch s₂ hs.2.2
  obtain ⟨acc₁, c₁, pa₁, upd₁, hacc₁, hifetch₁, hreg₁, hI₁, hok₁, hcode₁⟩ := hf₁.inScope
  obtain ⟨acc₂, c₂, _, _, hacc₂, _, _, hI₂, _, _⟩ := hf₂.inScope
  have hcfgEq : c₁ = c₂ := by
    have hwN := WalkCongr.walkRegsEq_fetchInstrRegs_none hwregs
    have hce := WalkCongr.cfgAt_eq_of_walkRegsEq
      (s1 := { s₁ with regs := fetchInstrRegs s₁.regs none })
      (s2 := { s₂ with regs := fetchInstrRegs s₂.regs none }) hwN s₁.regs._PC
    have h1 := hI₁.cfg
    have h2 : cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC = some c₂ := by
      rw [hpcEq]; exact hI₂.cfg
    rw [h1, h2] at hce
    exact Option.some.inj hce
  subst hcfgEq
  have hI₂' : InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC acc₂ c₁ := by
    rw [hpcEq]; exact hI₂
  have htab : ∀ a ∈ (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, S.lab.pubMem (a + i) :=
    hf₁.tables s₁.regs._PC c₁ fetchAccess hI₁.cfg
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    fetchInstr_pair_weak hpcEq hf₁.aligned hf₁.a64 hf₂.a64 hf₁.legal hf₂.legal hf₁.el0 hf₂.el0
      hf₁.no32 hf₂.no32 hf₁.secValid hf₂.secValid hf₁.nonSecure hf₂.nonSecure
      hf₁.ssOff hf₂.ssOff hacc₁ hacc₂ hreg₁ hf₁.mdeOff hf₁.hdeOff hf₁.tlbOff hf₁.rmeOff
      hwregs hs.1.choice hs.1.occ hs.1.mem htab hifetch₁ hI₁ hI₂' hf₁.lse2On hf₂.lse2On
      hok₁ hcode₁
  have htrEq : translate c₁ (memOf s₂) fetchAccess s₂.regs._PC =
      translate c₁ (memOf s₁) fetchAccess s₁.regs._PC := by
    rw [← hpcEq]
    refine IsaWitness.Std.Translate.readSetLocal c₁ fetchAccess s₁.regs._PC (memOf s₁) (memOf s₂)
      fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hs.1.mem (a + i) (htab a ha i hi)]
  let gp := fetchInstrGp (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC)
  refine ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, ?_, ?_⟩
  · refine ⟨⟨?_, htcs₁.trans (hs.1.choice.trans htcs₂.symm), htocc, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [htregs₁, htregs₂]; exact agree_fetchInstrRegs hs.1.regs gp
    · intro a ha
      rw [htmem₁, htmem₂]
      exact applyUpdate_get?_agree hs.1.mem upd₁ a ha
    · rw [htregs₁]; exact hinvF s₁.regs gp hs.1.inv
    · rw [htregs₂]; exact hinvF s₂.regs gp hs.1.inv'
    · exact hsinvF s₁ t₁ c₁ pa₁ upd₁ hs.2.1 hI₁.cfg hok₁ htregs₁ htmem₁ htcs₁
    · exact hsinvF s₂ t₂ c₁ pa₁ upd₁ hs.2.2 hI₂.cfg (htrEq ▸ hok₁) (htrEq ▸ htregs₂) htmem₂ htcs₂
  · rw [htregs₁, htregs₂]
    exact WalkCongr.walkRegsEq_fetchInstrRegs hwregs gp

/-- O11 `SFetchPairAt` discharge using `WalkRegsEq` instead of `UserContentRegsEq` (for labels
whose `SLow S` implies `WalkRegsEq`, e.g. when scope pins non-`cyclePubE` walk registers). -/


theorem sFetchPairAt_weak₀ {S : SLab} {q₀ : State → Prop}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hwregs : ∀ s₁ s₂, SLow ⟨S.lab, q₀⟩ s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, q₀ s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, q₀ s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue ⟨S.lab, q₀⟩ S S (fun _ => True) := by
  intro s₁ s₂ hs
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, hslow, _⟩ :=
    sFetchPairAt_walkPair₀ hpcPub hfetch hinvF hsinvF hs (hwregs s₁ s₂ hs)
  unfold SPairAt
  rw [hfi₁, hfi₂]
  exact ⟨⟨rfl, trivial⟩, ⟨es₁, es₂, hev₁, hev₂, hevEq⟩, hslow⟩

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `instructionExecute_spair_fetchedW_nu` from the start label `⟨S.lab, q₀⟩` to `S`: `FetchReady`
is asked only before the fetch. -/
theorem instructionExecute_spair_fetchedW_nu₀ [IsaWitness.ModelIface.ModelFacts.ForArch]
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
  obtain ⟨hno, hfpA, hamb, hcond, hrest, -, hfpE, hreads, hen, hss, -⟩ := cyclePubE_joint
  rw [← hS] at hno hfpA hamb hcond hrest hfpE hreads hen hss
  have hF := sFetchPairAt_weak₀ (hS ▸ cyclePubE_pc) hwregs hfetchR hinvF hsinvF
  have hpre : SPairM eraseValue ⟨S.lab, q₀⟩ S ⟨S.lab, q₀⟩ Eq userPrefix userPrefix :=
    userPrefix_spair (S := ⟨S.lab, q₀⟩) (fun s h => hz s (hS₀ s h)) hno hinvP hsinvP₀
  have hfa : SPairM eraseValue ⟨S.lab, q₀⟩ S ⟨S.lab, q₀⟩ Eq userFetchAddr userFetchAddr :=
    userFetchAddr_spair (S := ⟨S.lab, q₀⟩) (fun s h => ha64 s (hS₀ s h)) (hS ▸ cyclePubE_pc) hfpA
      hinvA hsinvA₀
  refine instructionExecute_spairAt_nu (S1 := ⟨S.lab, q₀⟩) (SLab.Le.refl S) (SLab.Le.refl S) hpre
    (fetchAt_spair (fun s h => ha64 s (hS₀ s h)) hfa hF (fun u t f h => hP u t f (hS₀ u h)))
    ?_ hdec (retired_spair hoff huser hamb hinvQ hpmuR) (fun t e r h => hund t e r (hS₀ t h)) ?_
  · rintro ⟨enc, w⟩ hPf
    obtain rfl : enc = .__A64 := hPa _ hPf
    exact userMid_spair w hemu hoff huser hamb hinvQ hpmuS hspe hcond hrest (hinvR w) hinvC
      (hsinvM w)
  · rw [← stepInt_userEnd]
    exact userEnd_spair_discharged hready hreads hfpE hinvE hen hss hsinvE

end CertiFFI.Card.Rules.Release.TwoRun
