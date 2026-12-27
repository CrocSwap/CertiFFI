/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCycles
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixBody
public import OSWitness.Standard.V1Call
public import OSWitness.Deploy.ArrivalView

/-!
# View preservation on the signer's raw environment segments

A raw environment action carries EnvStepSC, which excludes peer writes, or is an arriving
interrupt, which the program does not see.
An arbitrary EnvChain admits peer writes and is insufficient here. Follow
the kernel's current vvar regions and their top-byte aliases.
-/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Machine OSWitness.Standard OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {tid : Nat} {F : VA → Prop} {k k' : LinuxK} {s p : State}

private theorem userRegs_eq (h : p.regs = s.regs) : (userSide p).regs = (userSide s).regs := by
  change userRegs p = userRegs s
  simp only [userRegs, IsaWitness.Std.UserView.projRegs, h]

theorem viewKept_same (h : SameRM s p) :
    ViewKept (linuxOS vvar vdso fa) F k (userSide s) k (userSide p) := by
  refine ⟨userRegs_eq h.1.symm, fun _ => rfl, ?_⟩
  intro va _
  change (userMem p va <|> k.stored va) = (userMem s va <|> k.stored va)
  unfold userMem
  rw [IsaWitness.Release.Export.SvcFlatReadClosed.el0ReadByte_of_regs_mem
    h.1.symm h.2.symm]

private theorem envSC_kernel {u u' : UserSide}
    (h : EnvStepSC (linuxOS vvar vdso fa) k tid u k' u') :
    k'.rseqReg tid = k.rseqReg tid ∧ ∀ va, k'.lazyFree va → k.lazyFree va := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hc | hl | ⟨rfl, _⟩ | ⟨⟨_, _, _, _, _, _, rfl⟩, _⟩
  · exact ⟨rfl, fun _ h => h⟩
  · exact ⟨rfl, fun _ h => h⟩
  · obtain ⟨st, lz, eq, sub⟩ := hc.1
    subst k'
    exact ⟨rfl, sub⟩
  · obtain ⟨st, lz, eq, sub⟩ := hl.1
    subst k'
    exact ⟨rfl, sub⟩
  · exact ⟨rfl, fun _ h => h⟩
  · exact ⟨rfl, fun _ h => h⟩

theorem viewKept_envSC (h : EnvStepSC (linuxOS vvar vdso fa) k tid (userSide s) k' (userSide p))
    (regs : p.regs = s.regs) (lazy : ∀ va, F va → ¬ k.lazyFree va)
    (rseq : ∀ r, k.rseqReg tid = some r → ∀ va, F va → ¬ InBuffersT (linuxRseq r.1).kernelFields va)
    (sep : ∀ va, F va → ∀ w, VvarByte k w → ¬ TagAlias w va) :
    ViewKept (linuxOS vvar vdso fa) F k (userSide s) k' (userSide p) := by
  have mem : ∀ va, (userSide p).mem va = (userSide s).mem va →
      space.content k (userSide p) va = space.content k (userSide s) va := by
    intro va e
    change ((userSide p).mem va <|> k.stored va) = ((userSide s).mem va <|> k.stored va)
    rw [e]
  refine ⟨userRegs_eq regs, ?_⟩
  rcases h with ⟨hk, hv⟩ | ⟨hk, hh⟩ | hc | hl | ⟨hk, hr⟩ | ⟨⟨_, _, _, _, _, _, hk⟩, hu⟩
  · subst k'
    have hm : MemConfinedT (vvarBytes k) (userSide s).mem (userSide p).mem := by
      have := hv.2.2.1
      rwa [show (linuxOS vvar vdso fa).provided.kernelRegions = vvarBytes from
        provided_kernelRegions vvar] at this
    exact ⟨fun _ => rfl, fun va hf => mem va (hm va fun ⟨w, hw, ht⟩ =>
      sep va hf w ((inBuffers_vvarBytes k w).mp hw) ht)⟩
  · subst k'
    exact ⟨fun _ => rfl, fun va _ => mem va (congrFun hh.2.1 va)⟩
  · exact ⟨hc.2.2.1, fun va _ => hc.2.2.2.1 va⟩
  · refine ⟨hl.2.2.1, fun va hf => ?_⟩
    exact (hl.2.2.2.2 va).resolve_right fun hz => lazy va hf hz.1
  · subst k'
    refine ⟨fun _ => rfl, fun va hf => mem va ?_⟩
    cases reg : k.rseqReg tid with
    | none =>
      simp only [show (linuxOS vvar vdso fa).threads.rseq = linuxRseqOf from rfl,
        linuxRseqOf, reg, Option.map_none, RseqUpdate] at hr
      rw [hr]
    | some r =>
      simp only [show (linuxOS vvar vdso fa).threads.rseq = linuxRseqOf from rfl,
        linuxRseqOf, reg, Option.map_some] at hr
      exact hr.1 va (rseq r reg va hf)
  · subst k'
    exact ⟨fun _ => rfl, fun va _ => mem va (congrFun (congrArg UserSide.mem hu) va)⟩

variable {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {s0 : State} {kS : LinuxK} {seq : List RunStep}
  {ks : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}

open OSWitness.Deploy.MemLink

private theorem raw_env
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    {m : Nat} {u : RunStep} (h : seq[m]? = some u) (he : u.env = true)
    (hk : ks[m]? = some k) :
    ∃ l, ks[m + 1]? = some l ∧ EnvAtomicStep (linuxOS vvar vdso fa) D tidOf k l u := by
  have action := run.2.2.1.1 m u h
  cases kind : u.kind with
  | cycle =>
    rw [kind] at action
    exact absurd (he.symm.trans action.1) (by decide)
  | atomic r w y sp =>
    rw [kind] at action
    obtain ⟨⟨a, l, ha, hl, acts⟩, _⟩ := action
    cases Option.some.inj (ha.symm.trans hk)
    refine ⟨l, hl, ?_⟩
    rcases acts with act | act | act
    · exact absurd (he.symm.trans act.1) (by decide)
    · exact absurd (he.symm.trans act.1) (by decide)
    · exact act

/-- Starting at the entry record, propagate a kernel property through
each intermediate raw record. Own cycles stutter. Environment actions
preserve registration and can only shrink the lazy-free set. -/
theorem kernel_at_cycle_prefix {i0 i : Nat} {Q : LinuxK → Prop}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    (cycles : OnlyCycles main seq i0 i)
    (entry : ∀ l, SegStart main seq ks i0 l → Q l)
    (stable : ∀ a b : LinuxK, b.rseqReg (tidOf main) = a.rseqReg (tidOf main) →
      (∀ va, b.lazyFree va → a.lazyFree va) → Q a → Q b)
    (j : Nat) (l : LinuxK) (hl : ks[j]? = some l)
    (lo : i0 ≤ ownIdx main seq j) (hi : ownIdx main seq j ≤ i) : Q l := by
  induction j generalizing l with
  | zero =>
    change i0 ≤ 0 at lo
    exact entry l (.inl ⟨Nat.eq_zero_of_le_zero lo, hl⟩)
  | succ j ih =>
    have lim := (List.getElem?_eq_some_iff.mp hl).choose
    have len : ks.length = seq.length + 1 := run.1
    have bound : j < seq.length := by omega
    have hj : seq[j]? = some seq[j] := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
    have hk : ks[j]? = some ks[j] := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
    have hn := run.2.2.2.2.1 j _ hj
    cases env : seq[j].env with
    | true =>
      have eq : ownIdx main seq (j+1) = ownIdx main seq j := by
        apply ownIdx_env
        refine ⟨by omega, ?_⟩
        intro m t low high ht
        have : m = j := by omega
        subst m
        cases Option.some.inj (hj.symm.trans ht)
        exact env
      rw [eq] at lo hi
      obtain ⟨b, hb, step⟩ := raw_env run hj env hk
      cases Option.some.inj (hl.symm.trans hb)
      rcases step with ⟨_, _, _, _, _, _, sc, _⟩ | ⟨_, record, _⟩
      rotate_left
      · rw [record]; exact ih _ hk lo hi
      rw [hn] at sc
      obtain ⟨reg, lazy⟩ := envSC_kernel sc
      exact stable _ _ reg lazy (ih _ hk lo hi)
    | false =>
      rw [ownIdx_next hj hn env] at lo hi
      rcases Nat.eq_or_lt_of_le lo with eq | lt
      · exact entry l (.inr ⟨j, _, hj, hn, env, eq.symm, hl⟩)
      have kind := cycles j _ hj hn env (by omega) (by omega)
      have same := run.2.2.2.2.2.2.1 j _ _ hj kind hk
      cases Option.some.inj (same.symm.trans hl)
      exact ih _ hk (by omega) (by omega)

theorem kernel_at_segStart {i0 i : Nat} {Q : LinuxK → Prop}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    (lo : i0 ≤ i) (cycles : OnlyCycles main seq i0 i)
    (entry : ∀ l, SegStart main seq ks i0 l → Q l)
    (stable : ∀ a b : LinuxK, b.rseqReg (tidOf main) = a.rseqReg (tidOf main) →
      (∀ va, b.lazyFree va → a.lazyFree va) → Q a → Q b)
    (start : SegStart main seq ks i k) : Q k := by
  rcases start with ⟨rfl, hk⟩ | ⟨j, st, hj, hn, he, idx, hk⟩
  · exact entry k (.inl ⟨Nat.eq_zero_of_le_zero lo, hk⟩)
  · apply kernel_at_cycle_prefix run cycles entry stable _ _ hk
    · rwa [ownIdx_next hj hn he, idx]
    · rw [ownIdx_next hj hn he, idx]
      exact Nat.le_refl _

private theorem raw_adjacent
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    {m : Nat} {u t : RunStep} (hu : seq[m]? = some u) (ht : seq[m + 1]? = some t) :
    SameRM u.post t.pre := by
  have hn := run.2.2.2.2.1
  obtain ⟨_, _, mem, regs⟩ := run.2.2.1
  exact ⟨(regs m (m + 1) u t hu ht (by omega) ((hn _ _ hu).trans (hn _ _ ht).symm)
    (fun _ _ _ _ _ => by omega)).symm, (mem _ _ _ hu ht).symm⟩

/-- Walk just the raw environment interval preceding step j, retaining the
original footprint across every migration, lazy release and rseq update. -/
private theorem viewKept_interval
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    {m j : Nat} {t : RunStep} (ht : seq[j]? = some t) (last : ks[j]? = some k')
    (env : EnvSeg seq m j) (first : ks[m]? = some k)
    (before : ∀ u, seq[m]? = some u → SameRM s u.pre)
    (lazy : ∀ va, F va → ¬ k.lazyFree va)
    (rseq : ∀ r, k.rseqReg (tidOf main) = some r → ∀ va, F va →
      ¬ InBuffersT (linuxRseq r.1).kernelFields va)
    (sep : ∀ va, F va → ∀ w, VvarByte k w → ¬ TagAlias w va) :
    ViewKept (linuxOS vvar vdso fa) F k (userSide s) k' (userSide t.pre) := by
  have le := env.1
  induction alt : j - m generalizing m s k with
  | zero =>
    have eq : m = j := by omega
    subst m
    cases Option.some.inj (first.symm.trans last)
    exact viewKept_same (before t ht)
  | succ n ih =>
    have lt : m < j := by omega
    have bound := (List.getElem?_eq_some_iff.mp ht).choose
    have hu : seq[m]? = some seq[m] := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
    have same := before _ hu
    obtain ⟨l, hl, step⟩ := raw_env run hu (env.2 m _ (Nat.le_refl _) lt hu) first
    have facts : l.rseqReg (tidOf main) = k.rseqReg (tidOf main) ∧
        (∀ va, l.lazyFree va → k.lazyFree va) ∧
        ViewKept (linuxOS vvar vdso fa) F k (userSide seq[m].pre) l (userSide seq[m].post) := by
      rcases step with ⟨_, _, _, _, _, _, sc, _, regs, _⟩ | ⟨_, record, arrives, _⟩
      · rw [run.2.2.2.2.1 _ _ hu] at sc
        obtain ⟨registration, subset⟩ := envSC_kernel sc
        exact ⟨registration, subset, viewKept_envSC sc regs lazy rseq sep⟩
      · subst record
        refine ⟨rfl, fun _ h => h, ?_⟩
        rw [arrives.userSide]
        exact viewKept_same ⟨rfl, rfl⟩
    obtain ⟨registration, subset, kept⟩ := facts
    have regions : l.regions = k.regions := funext kept.2.1
    have sep' : ∀ va, F va → ∀ w, VvarByte l w → ¬ TagAlias w va := by
      simp only [VvarByte, regions]
      exact sep
    have tail : EnvSeg seq (m + 1) j :=
      ⟨lt, fun i u lo hi h => env.2 i u (by omega) hi h⟩
    have rest := ih tail hl (fun _ h => raw_adjacent run hu h)
      (fun va hf hz => lazy va hf (subset va hz))
      (fun r h => rseq r (registration.symm.trans h)) sep' lt (by omega)
    exact viewKept_trans _ (viewKept_same same) (viewKept_trans _ kept rest)

/-- B3's content and register preservation at the actual pre-action
state. This needs only exclusions for lazy-free and kernel-updated
bytes at the start of the segment. -/
theorem segEnds_viewKept
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    {i : Nat} (ends : SegEnds main s0 seq ks i k s k' p)
    (lazy : ∀ va, F va → ¬ k.lazyFree va)
    (rseq : ∀ r, k.rseqReg (tidOf main) = some r → ∀ va, F va →
      ¬ InBuffersT (linuxRseq r.1).kernelFields va)
    (sep : ∀ va, F va → ∀ w, VvarByte k w → ¬ TagAlias w va) :
    ViewKept (linuxOS vvar vdso fa) F k (userSide s) k' (userSide p) := by
  rcases ends with ⟨_, hk, rfl, j, t, env, ht, _, hl, rfl⟩ |
      ⟨m, j, u, t, env, hu, _, ht, _, _, hk, rfl, hl, rfl⟩
  · refine viewKept_interval run ht hl env hk ?_ lazy rseq sep
    intro u hu
    obtain ⟨v, hv, _, regs⟩ := run.2.2.2.1
    cases Option.some.inj (hv.symm.trans hu)
    exact ⟨regs.symm, (run.2.2.1.2.1 _ hu).symm⟩
  · exact viewKept_interval run ht hl env hk (fun _ h => raw_adjacent run hu h) lazy rseq sep

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
