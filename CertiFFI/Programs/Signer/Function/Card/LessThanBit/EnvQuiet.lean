module
public import OSWitness.Deploy.ArrivalView
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuietIsolation
public import OSWitness.Linux.VdsoFacts
public import OSWitness.Standard.V1CallLinuxA
public import OSWitness.Standard.Statements
public import OSWitness.Deploy.Env
public import CertiFFI.Card.Bridge.Release.Export.SvcFlatReadClosed
/-! # CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet

`LinuxQuiet` across environment steps (for dropping `LinuxQuiet` from `TrustV`'s `OwnStepW`).
`LinuxQuiet tid F k u` reads `u` only through the content's `rseq_cs` bytes; its other fields are
facts of `k`. Per `EnvStep` (GB10 Linux contract):
* `ContentPreserving` / `LazyZero`: `k' = setResidency k st lz` with `lz ⊆ k.lazyFree` (spine3), so
  the `k`-fields are kept and `lazy` follows; `rseq_cs` bytes are kept or (lazy-free) read `0`;
* `RseqUpdate`: `rseq_cs` is `zeroFields` (spine3): kept or all `0`;
* `HwFlagUpdate`: user memory kept;
* `VvarUpdate` / `PeerWrite`: memory changes only at vvar bytes / synchronization locations and
  other threads' footprints, which `RseqCsIsolated` keeps away from `rseq_cs`;
* `SignalArrival`: only the pending signals change, and `LinuxQuiet` doesn't speak of them.
`RseqCsIsolated tid k` is a fact of `k`'s registration, vvar bytes, synchronization set and owners,
which no environment step changes. `quiet_envChain`: an environment chain keeps both. -/
@[expose] public section
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- `readLE` of `n` bytes reading `0` stays `0` when each byte is kept or becomes `0`. -/
theorem readLE_zero_keep {m m' : VA → Option (BitVec 8)} :
    ∀ {n : Nat} {va : VA}, readLE m va n = some 0 →
      (∀ i < n, m' (va + BitVec.ofNat 64 i) = m (va + BitVec.ofNat 64 i) ∨
        m' (va + BitVec.ofNat 64 i) = some 0#8) →
      readLE m' va n = some 0
  | 0, _, _, _ => rfl
  | n + 1, va, h0, h => by
    simp only [readLE] at h0 ⊢
    cases hb : m va with
    | none => simp [hb] at h0
    | some b =>
      cases hr : readLE m (va + 1#64) n with
      | none => simp [hb, hr] at h0
      | some r =>
        simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h0
        have hb0 : b.toNat = 0 := by omega
        have hr0 : r = 0 := by omega
        subst hr0
        have ih : readLE m' (va + 1#64) n = some 0 := readLE_zero_keep hr fun i hi => by
          have e : va + 1#64 + BitVec.ofNat 64 i = va + BitVec.ofNat 64 (i + 1) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rw [e]; exact h (i + 1) (Nat.succ_lt_succ hi)
        have h1 : m' va = some 0#8 := by
          have := h 0 (Nat.succ_pos n)
          simp only [BitVec.add_zero] at this
          rcases this with e | e
          · rw [e, hb]; congr 1; exact BitVec.eq_of_toNat_eq (by simpa using hb0)
          · exact e
        simp [h1, ih]

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

/-- `LinuxQuiet` from the `k`-fields and the `rseq_cs` bytes of the new content (kept or `0`). -/
theorem linuxQuiet_of_bytes {tid : Nat} {F : VA → Prop} {k k' : LinuxK} {u u' : UserSide}
    (hq : LinuxQuiet tid F k u) (hh : HandledBlocked k' tid ↔ HandledBlocked k tid)
    (hth : k'.threads = k.threads) (hreg : k'.rseqReg tid = k.rseqReg tid)
    (hlz : ∀ va, F va → k'.lazyFree va → k.lazyFree va)
    (hb : ∀ a, k.rseqReg tid = some a → ∀ i < 8,
      space.content k' u' (a.1 + 8#64 + BitVec.ofNat 64 i) =
          space.content k u (a.1 + 8#64 + BitVec.ofNat 64 i) ∨
        space.content k' u' (a.1 + 8#64 + BitVec.ofNat 64 i) = some 0#8) :
    LinuxQuiet tid F k' u' :=
  { handled := hh.mpr hq.handled
    single := hth.trans hq.single
    rseq := fun a ha => by
      rw [hreg] at ha
      exact ⟨readLE_zero_keep (hq.rseq a ha).1 (hb a ha), (hq.rseq a ha).2⟩
    low := fun a ha => by rw [hreg] at ha; exact hq.low a ha
    lazy := fun va hF hl => hq.lazy va hF (hlz va hF hl) }

/-- One environment step keeps `LinuxQuiet` and `RseqCsIsolated`. -/
theorem quiet_envStep {tid : Nat} {F : VA → Prop} {k k' : LinuxK} {u u' : UserSide}
    (h : EnvStep (linuxOS vvar vdso fa) k tid u k' u') (hq : LinuxQuiet tid F k u)
    (hi : RseqCsIsolated tid k) : LinuxQuiet tid F k' u' ∧ RseqCsIsolated tid k' := by
  have kept : ∀ {m m' : VA → Option (BitVec 8)} (va : VA), m' va = m va →
      (m' va <|> k.stored va) = (m va <|> k.stored va) := fun va e => by rw [e]
  have same : ∀ (u' : UserSide), (∀ a, k.rseqReg tid = some a → ∀ i < 8,
      u'.mem (a.1 + 8#64 + BitVec.ofNat 64 i) = u.mem (a.1 + 8#64 + BitVec.ofNat 64 i)) →
      LinuxQuiet tid F k u' := fun u' hm =>
    linuxQuiet_of_bytes hq Iff.rfl rfl rfl (fun _ _ h => h) fun a ha i hi8 =>
      .inl (kept _ (hm a ha i hi8))
  rcases h with ⟨hk, hv⟩ | ⟨hk, hh⟩ | hc | hl | ⟨hk, hr⟩ | ⟨hk, hp⟩ | ⟨⟨_, _, _, _, _, _, hk⟩, hu⟩
  · -- vvar update: memory kept outside the vvar bytes
    rw [hk]
    have hm : MemConfinedT (vvarBytes k) u.mem u'.mem := by
      have := hv.2.2.1
      rwa [show (linuxOS vvar vdso fa).provided.kernelRegions = vvarBytes from
        provided_kernelRegions vvar] at this
    exact ⟨same u' fun a ha i hi8 => hm _ fun ⟨w, hb, ht⟩ =>
      (hi a ha i hi8).1 w ((inBuffers_vvarBytes k _).mp hb) ht, hi⟩
  · -- hardware flag update: memory kept
    rw [hk]
    exact ⟨same u' fun _ _ _ _ => congrFun hh.2.1 _, hi⟩
  · -- content-preserving residency change
    unfold ContentPreserving at hc
    obtain ⟨⟨st, lz, hk, hlz⟩, -, -, hcont, -⟩ := hc
    subst hk
    exact ⟨linuxQuiet_of_bytes hq Iff.rfl rfl rfl (fun va _ h => hlz va h)
      fun a _ i _ => .inl (hcont _), hi⟩
  · -- lazy zeroing
    unfold LazyZero at hl
    obtain ⟨⟨st, lz, hk, hlz⟩, -, -, -, hcont⟩ := hl
    subst hk
    refine ⟨linuxQuiet_of_bytes hq Iff.rfl rfl rfl (fun va _ h => hlz va h)
      fun a _ i _ => ?_, hi⟩
    rcases hcont (a.1 + 8#64 + BitVec.ofNat 64 i) with e | ⟨-, e⟩
    · exact .inl e
    · exact .inr e
  · -- rseq update: rseq_cs kept or zeroed
    rw [hk]
    refine ⟨linuxQuiet_of_bytes hq Iff.rfl rfl rfl (fun _ _ h => h) fun a ha i hi8 => ?_, hi⟩
    simp only [show (linuxOS vvar vdso fa).threads.rseq = linuxRseqOf from rfl, linuxRseqOf, ha,
      Option.map_some] at hr
    rcases hr.2.2.1 ⟨a.1 + 8#64, 8⟩ (by simp [linuxRseq]) with e | e
    · exact .inl (kept _ (e i hi8))
    · right
      show (u'.mem _ <|> k.stored _) = _
      rw [e i hi8]; rfl
  · -- peer write: memory kept off synchronization locations and other footprints
    rw [hk]
    refine ⟨same u' fun a ha i hi8 => Classical.byContradiction fun hne => ?_, hi⟩
    obtain ⟨-, hsy, how⟩ := hi a ha i hi8
    rcases hp.2.2 _ hne with hs | ⟨t', ht', hfp, -⟩
    · exact hsy hs
    · exact how t' ht' hfp
  · -- a signal from outside: only the pending signals change
    subst hk hu
    exact ⟨linuxQuiet_of_bytes hq Iff.rfl rfl rfl (fun _ _ h => h) fun _ _ _ _ => .inl rfl, hi⟩

/-- Same registers and memory: the same user side's memory, so `LinuxQuiet` carries over. -/
theorem linuxQuiet_of_sameRM {tid : Nat} {F : VA → Prop} {k : LinuxK} {s q : State}
    (h : SameRM s q) (hq : LinuxQuiet tid F k (userSide s)) : LinuxQuiet tid F k (userSide q) :=
  linuxQuiet_of_bytes hq Iff.rfl rfl rfl (fun _ _ h => h) fun a _ i _ => .inl (by
    show (OSWitness.Machine.userMem q _ <|> _) = (OSWitness.Machine.userMem s _ <|> _)
    unfold OSWitness.Machine.userMem
    rw [IsaWitness.Release.Export.SvcFlatReadClosed.el0ReadByte_of_regs_mem h.1.symm h.2.symm])

/-- **An environment chain keeps `LinuxQuiet` and `RseqCsIsolated`** (GB10 Linux contract, any
deployment whose effects are named `EnvStep`s). -/
theorem quiet_envChain {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tid : Nat}
    {F : VA → Prop} {k kp : (linuxOS vvar vdso fa).K} {s p : State}
    (h : EnvChain (linuxOS vvar vdso fa) D tid k s kp p) (hq : LinuxQuiet tid F k (userSide s))
    (hi : RseqCsIsolated tid k) : LinuxQuiet tid F kp (userSide p) ∧ RseqCsIsolated tid kp := by
  induction h with
  | done h => exact ⟨linuxQuiet_of_sameRM h hq, hi⟩
  | env h1 he _ _ _ ih =>
    obtain ⟨hq', hi'⟩ := quiet_envStep (D.envNamed _ _ _ _ _ he) (linuxQuiet_of_sameRM h1 hq) hi
    exact ih hq' hi'
  | arrive h1 ha _ ih =>
    exact ih (by rw [ha.userSide]; exact linuxQuiet_of_sameRM h1 hq) hi

/-- D2476. D-LINUXMAP (v) supplies the two address bounds at citation.
Raw disjointness (D-RSEQ), synchronization and ownership remain separate
obligations. For these low addresses, a top-byte alias is equality. -/
theorem rseqCsIsolated_of_low {tid : Nat} {k : LinuxK}
    (hvvar : ∀ w, VvarByte k w → w.toNat < 2 ^ 56)
    (hrseq : ∀ a, k.rseqReg tid = some a → ∀ i < 8,
      (a.1 + 8#64 + BitVec.ofNat 64 i).toNat < 2 ^ 56)
    (hraw : ∀ a, k.rseqReg tid = some a → ∀ i < 8,
      ¬ VvarByte k (a.1 + 8#64 + BitVec.ofNat 64 i) ∧
        ¬ k.syncSet (a.1 + 8#64 + BitVec.ofNat 64 i) ∧
        ∀ t', t' ≠ tid → k.owner (a.1 + 8#64 + BitVec.ofNat 64 i) ≠ some t') :
    RseqCsIsolated tid k := by
  intro a ha i hi
  obtain ⟨hne, hrest⟩ := hraw a ha i hi
  refine ⟨?_, hrest⟩
  intro w hw halias
  unfold TagAlias at halias
  rw [Nat.mod_eq_of_lt (hvvar w hw), Nat.mod_eq_of_lt (hrseq a ha i hi)] at halias
  exact hne (BitVec.eq_of_toNat_eq halias ▸ hw)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
