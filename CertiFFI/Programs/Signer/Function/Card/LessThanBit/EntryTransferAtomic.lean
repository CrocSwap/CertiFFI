/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRestoreWitness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRaw
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std OSWitness.Contract OSWitness.Machine OSWitness.Standard
open OSWitness.Linux OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness (stQ)
set_option autoImplicit false

/-- A contract step and its one-step view. The first raw step after seal
must be a cycle, so this view cannot by itself supply a post-seal run. -/
@[expose] def AtomicView (O : OSContract) (D : DeploymentConstraints O) (tidOf : Nat → O.Tid)
    (k : O.K) (p u : State) : Prop :=
  ∃ x st, st.pre = p ∧ st.post = u ∧ st.n = 0 ∧ KernelStep O Rat tidOf k k st ∧
    SuffixViewAt O Rat D tidOf 0 x p k [st] [k, k] [k, k] ∧
    sufPrev 0 p [st] 1 = some u ∧
    ∀ cyc, ¬ MemLink.SeqRunKFromWith O Rat D tidOf cyc 0 p k [st] [k, k]

/-- Use the raw EC comparison from KernelStep, including on asynchronous
entries where the exception syndrome can be stale. -/
@[expose] noncomputable def eventStep (O : OSContract) (n : Nat) (p t u : State) : RunStep :=
  let svc := (entryOf p t).ec = 0x15#6
  let nr := callNr (userSide t)
  let args := callArgs (userSide t)
  let changed := fun i : Nat => u.mem[i]? ≠ p.mem[i]?
  let rd := fun i => (svc ∧ BufPA p (O.calls.readsOf nr args) i) ∨ changed i
  let wr := fun i => (svc ∧ BufPA p (O.calls.writesOf nr args) i) ∨ changed i
  let sy := fun i => svc ∧ BufPA p (O.calls.syncOf nr args) i
  ⟨n, false, .atomic rd wr sy none, p, u⟩

theorem kernel_of_event {O : OSContract} (tidOf : Nat → O.Tid) (n : Nat)
    {k l : O.K} {p t u : State} (entry : EntryStep Rat p t)
    (event : O.Event p t k (tidOf n) (.resume u (tidOf n) l) ∨
      (O.Event p t k (tidOf n) (.block l) ∧ u = t)) :
    KernelStep O Rat tidOf k l (eventStep O n p t u) :=
  ⟨rfl, _, _, _, none, rfl, t, entry, event, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ h => nomatch h⟩

theorem atomic_of_event {O : OSContract} (D : DeploymentConstraints O) (tidOf : Nat → O.Tid)
    (k : O.K) {p t u : State} (entry : EntryStep Rat p t)
    (event : O.Event p t k (tidOf 0) (.resume u (tidOf 0) k)) :
    AtomicView O D tidOf k p u := by
  let st := eventStep O 0 p t u
  let x : RealRun := ⟨p.mem, fun n => if n = 0 then some p else none,
    fun n => if n = 0 then [u] else [], O.Output k⟩
  have step : KernelStep O Rat tidOf k k st :=
    kernel_of_event tidOf 0 entry (.inl event)
  refine ⟨x, st, rfl, rfl, rfl, step, ?_, rfl, ?_⟩
  · refine ⟨⟨[], rfl⟩, rfl, rfl, rfl, ?_, ?_, k, u, k, u, rfl, rfl, .done ⟨rfl, rfl⟩, rfl⟩
    · intro i b pos
      change [u][i]? = some b at pos
      cases i with
      | zero =>
        cases Option.some.inj pos
        exact ⟨0, st, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ i => simp at pos
    · intro i a b ka kb ha hb hka hkb
      change [u][i]? = some b at hb
      cases i with
      | succ i => simp at hb
      | zero =>
        cases Option.some.inj ha
        cases Option.some.inj hb
        cases Option.some.inj hka
        cases Option.some.inj hkb
        exact ⟨k, p, .done ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl,
          0, st, ⟨by decide, fun m _ h lt => by omega⟩, rfl, rfl, rfl, rfl⟩,
          .inr (.inl ⟨t, entry, event⟩)⟩
  · intro cyc run
    obtain ⟨first, pos, kind, _⟩ := run.2.2.2.1
    cases Option.some.inj pos
    cases kind

/-- The same IRQ permits both views even after requiring exact atomic
footprints and view indices. Only the unchanged outcome satisfies B2. -/
theorem atomic_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ (D : DeploymentConstraints (linuxOS vvar vdso fa)) (t bad : State),
      EntryStep Rat stQ t ∧
      (linuxOS vvar vdso fa).Event stQ t (kW 0) (0 : Nat) (.resume stS (0 : Nat) (kW 0)) ∧
      (linuxOS vvar vdso fa).Event stQ t (kW 0) (0 : Nat) (.resume bad (0 : Nat) (kW 0)) ∧
      AtomicView (linuxOS vvar vdso fa) D id (kW 0) stQ stS ∧
      CardEntryS 0x80#64 0#64 0#64 stS ∧ ResidentX 0x80#64 0#64 0#64 stS ∧
      AtomicView (linuxOS vvar vdso fa) D id (kW 0) stQ bad ∧
      ResidentX 0x80#64 0#64 0#64 bad ∧ ¬ CardEntryS 0x80#64 0#64 0#64 bad := by
  let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
    (V1Cfg.gb10Chip_agree features _)
    (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
  obtain ⟨t, bad, _, entry, _, good, _, sys, res, _, other, _, resBad, _, _, fail⟩ :=
    restore_input vvar vdso fa 0
  exact ⟨D, t, bad, entry, good, other, atomic_of_event D id (kW 0) entry good, sys, res,
    atomic_of_event D id (kW 0) entry other, resBad, fail⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
