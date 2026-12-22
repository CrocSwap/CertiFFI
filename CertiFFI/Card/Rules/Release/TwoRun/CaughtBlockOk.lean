/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Internal.Off.SpePre
public import CertiFFI.Card.Rules.Release.TwoRun.CycleInstrNoUndef
public import CertiFFI.Card.Rules.Release.TwoRun.SBridge
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleBody
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-!
# `Release.TwoRun.CaughtBlockOk`: the caught block runs normally (CT0 T6 (2a))

`caughtBlock_ok`: if each phase of the caught block (fetch address and fetch, `userMid`,
`__DecodeExecute`, the retired PMU event) has a normal run from every state of its label, the
labels being those of `instructionExecute_spairAt_nu`'s `hff` / `hmid` / `hdec` pairings, then the
caught block has a normal run from every `S1` state. The phase labels are reached by reading the
pairings on the diagonal pair `(t, t)`. `hund_of_ok`: a block with a normal run raises no
error, so `hund` holds.
Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]

/-- A diagonal read of a pairing at a normal run: the end state is `SLow` with itself. -/
theorem spairM_diag_slow {ε α : Type} {S Se S' : SLab} {V : α → α → Prop}
    {m : EStateM ε State α} {t u : State} {a : α} (h : SPairM er S Se S' V m m)
    (ht : SLow S t t) (hr : m t = .ok a u) : V a a ∧ SLow S' u u := by
  have hp := h t t ht
  unfold SPairAt at hp
  rw [hr] at hp
  exact ⟨hp.1, hp.2.2⟩

/-- **T6 (2a).** The caught block has a normal run from every `S1` state whose phases do. -/
theorem caughtBlock_ok {S1 S2 S3 S4 Se : SLab} {P : __InstrEnc × BitVec 32 → Prop}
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
    (okret : ∀ u, SLow S4 u u → ∃ u', (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) u = .ok () u')
    {t : State} (ht : SLow S1 t t) : ∃ r, caughtBlock real t = .ok () r := by
  obtain ⟨f, u1, h1⟩ := okff t ht
  obtain ⟨⟨-, hP⟩, hu1⟩ := spairM_diag_slow hff ht h1
  obtain ⟨u2, h2⟩ := okmid f u1 hP hu1
  obtain ⟨-, hu2⟩ := spairM_diag_slow (hmid f hP) hu1 h2
  obtain ⟨u3, h3⟩ := okdec f u2 hP hu2
  obtain ⟨-, hu3⟩ := spairM_diag_slow (hdec f hP) hu2 h3
  obtain ⟨u4, h4⟩ := okret u3 hu3
  refine ⟨u4, ?_⟩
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

/-- A computation with a normal run raises no error there. -/
theorem hund_of_ok {t r : State} {e : exception} (hok : ∃ r', caughtBlock real t = .ok () r')
    (h : caughtBlock real t = .error (.User e) r) : ¬ UndefLike e := by
  obtain ⟨r', h'⟩ := hok
  rw [h'] at h
  cases h

/-- `okmid` from `userMid_spair`'s own premises: on the diagonal of a label `S` whose states
have no emulator opcode, debug off and a user context, whose PMU event keeps the label
(`QuietChoicePair`, read at `(u, u)`) and whose bookkeeping state `midState` stays in it,
`userMid` runs normally. -/
theorem userMid_ok {S : SLab} (w : BitVec 32) {u : State}
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hpmu : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hsinvM : ∀ (v : State) (c : BitVec 4), S.sinv v → S.sinv (midState w v c))
    (hu : SLow S u u) : ∃ u', userMid .__A64 w u = .ok () u' := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
  rw [userMid_run' w u (hemu u hu.2.1)]
  obtain ⟨v, hv, -⟩ := IsaWitness.Std.Debug.Off.pmu_quiet u (hoff u hu.2.1) (huser u hu.2.1)
    PMU_EVENT_INST_SPEC
  have hvS : S.sinv v := (hpmu u u v v () () hu hv hv).2.1
  obtain ⟨u', hu', -⟩ := IsaWitness.Std.Debug.Off.spePre_quiet (midState w v (midCond v))
    (hoff _ (hsinvM v _ hvS))
  refine ⟨u', ?_⟩
  simp only [EStateM.bind, hv]
  exact hu'

end CertiFFI.Card.Rules.Release.TwoRun
