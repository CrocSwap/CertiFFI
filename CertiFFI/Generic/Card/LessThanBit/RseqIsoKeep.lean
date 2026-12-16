module
public import CertiFFI.Generic.Card.LessThanBit.EnvQuiet
public import OSWitness.Deploy.Premise
/-! # CertiFFI.Generic.Card.LessThanBit.RseqIsoKeep

`RseqCsIsolated` across the card thread's kernel events (Doug (a), 19:58Z: trusted at `ks[i0]`,
carried by `J`). `RseqCsIsolated tid k` reads only `k.rseqReg`, `k.regions` (through `VvarByte`),
`k.syncSet` and `k.owner` (`IsoFields`). Every `linuxOS` step on the card's resume and wake paths
keeps those four fields:
* an asynchronous entry is classified silent or unresolved (`AsyncEvent`); silent is
  `setResidency` (`stored`, `lazyFree` only);
* `ReturnAs` keeps `k` or delivers a signal: `dequeue`, `NoHandler` and `HandlerEntry` are
  `SigOnly` (`withSig`: `sig` only);
* `SwitchFrom` saves the registers (`save`: `saved` only) and returns to a peer.
`rseqIso_resume`: an asynchronous resume event keeps it; `rseqIso_wake`: the wake step (the
antecedent of `J`'s `hWake`) keeps it. No new trust: all from the frozen OSW definitions. -/
@[expose] public section
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)

namespace CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

/-- The four `k`-fields `RseqCsIsolated` reads. -/
def IsoFields (k k' : LinuxK) : Prop :=
  k'.rseqReg = k.rseqReg ∧ k'.regions = k.regions ∧ k'.syncSet = k.syncSet ∧ k'.owner = k.owner

theorem IsoFields.rfl' (k : LinuxK) : IsoFields k k := ⟨rfl, rfl, rfl, rfl⟩

theorem IsoFields.trans {k₁ k₂ k₃ : LinuxK} (h₁ : IsoFields k₁ k₂) (h₂ : IsoFields k₂ k₃) :
    IsoFields k₁ k₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem rseqCsIsolated_of_iso {tid : Nat} {k k' : LinuxK} (h : IsoFields k k')
    (hi : RseqCsIsolated tid k) : RseqCsIsolated tid k' := by
  obtain ⟨hr, hg, hs, ho⟩ := h
  intro a ha i hi8
  rw [hr] at ha
  have hv : VvarByte k' = VvarByte k := by
    funext va; simp only [VvarByte, hg]
  rw [hv, hs, ho]
  exact hi a ha i hi8

theorem iso_sigOnly {k k' : LinuxK} (h : SigOnly k k') : IsoFields k k' := by
  obtain ⟨s, rfl⟩ := h; exact IsoFields.rfl' k

theorem iso_save (k : LinuxK) (tid : Nat) (r : UserRegs) :
    IsoFields k (linuxThreads.save k tid r) := IsoFields.rfl' k

theorem iso_setResidency (k : LinuxK) (st : VA → Option (BitVec 8)) (lz : VA → Prop) :
    IsoFields k (space.setResidency k st lz) := IsoFields.rfl' k

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

theorem iso_deliverCore {u : UserSide} {k : LinuxK} {tid : Nat} {sig : Signal} {forced : Bool}
    {s' : State} {tid' : Nat} {k' : LinuxK}
    (h : (linuxOS vvar vdso fa).DeliverCore u k tid sig forced (.resume s' tid' k')) :
    IsoFields k k' := by
  rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, t, k₁, hd, -, ho⟩
  · cases h
  · cases h
  · cases ho
    change deliverWith vdso _ _ _ _ _ _ at hd
    unfold deliverWith at hd
    dsimp only at hd
    by_cases hh : (k.sig.action sig.num).handler = sigDfl ∨ (k.sig.action sig.num).handler = sigIgn
    · rw [if_pos hh] at hd
      exact iso_sigOnly hd.2.1
    · rw [if_neg hh] at hd
      obtain ⟨-, -, -, -, -, -, -, -, hs, -⟩ := hd
      exact iso_sigOnly hs

theorem iso_deliver {u : UserSide} {k : LinuxK} {tid : Nat} {sig : Signal} {forced : Bool}
    {s' : State} {tid' : Nat} {k' : LinuxK}
    (h : (linuxOS vvar vdso fa).Deliver u k tid sig forced (.resume s' tid' k')) :
    IsoFields k k' := by
  rcases h with ⟨-, k₁, u₁, hq, -, hc⟩ | ⟨-, hc⟩
  · exact (iso_sigOnly (k := k) (k' := k₁) hq.1).trans (iso_deliverCore hc)
  · exact iso_deliverCore hc

theorem iso_returnAs {u : UserSide} {k : LinuxK} {tid : Nat} {s' : State} {tid' : Nat}
    {k' : LinuxK} (h : (linuxOS vvar vdso fa).ReturnAs u k tid (.resume s' tid' k')) :
    IsoFields k k' := by
  rcases h with ⟨-, t, -, -, ho⟩ | ⟨sig, -, hd⟩
  · cases ho; exact IsoFields.rfl' k
  · exact iso_deliver hd

theorem iso_returnToUser {u : UserSide} {k : LinuxK} {tid : Nat} {s' : State} {tid' : Nat}
    {k' : LinuxK} (h : (linuxOS vvar vdso fa).ReturnToUser u k tid (.resume s' tid' k')) :
    IsoFields k k' := by
  rcases h with h | h | ⟨t', r, -, -, -, h⟩
  · exact iso_returnAs h
  · cases h
  · exact (iso_save k tid u.regs).trans (iso_returnAs h)

/-- An entry whose vector offset is the IRQ slot (`card_exit_irq`: PC bits 8:7 = 1) is not
synchronous. -/
theorem entry_async_of_irq {p t : State} (h : t.regs._PC.extractLsb' 7 2 = 1#2) :
    (entryOf p t).kind ≠ .sync := by
  simp only [entryOf, entryKindOf, h]
  decide

/-- **An asynchronous resume event keeps `RseqCsIsolated`.** -/
theorem rseqIso_resume {p t s' : State} {k k' : LinuxK} {tid tid' : Nat}
    (hev : (linuxOS vvar vdso fa).Event p t k tid (.resume s' tid' k'))
    (hasync : (entryOf p t).kind ≠ .sync) (hi : RseqCsIsolated tid k) :
    RseqCsIsolated tid k' := by
  refine rseqCsIsolated_of_iso ?_ hi
  rcases hev with ⟨_, _, h⟩ | hev
  · exact absurd h (by simp)
  rw [if_neg hasync] at hev
  obtain ⟨cls, -, hc⟩ := hev
  cases cls with
  | silent =>
    obtain ⟨u', k₁, hs, hr⟩ := hc
    obtain ⟨-, ⟨st, lz, rfl⟩, -⟩ := hs
    exact (iso_setResidency k st lz).trans (iso_returnToUser hr)
  | unresolved sig => exact iso_deliver hc
  | resolved => exact hc.elim
  | emulated => exact hc.elim

/-- **The wake step keeps `RseqCsIsolated`** (the antecedent of `J`'s `hWake`). -/
theorem rseqIso_wake {p s' : State} {k k' : LinuxK} {tid : Nat}
    (hw : ∃ r, (linuxOS vvar vdso fa).threads.saved k tid = some r ∧
      ((∃ r', WakeRegs r r' ∧ (linuxOS vvar vdso fa).ReturnAs
          ⟨r', (userSide p).map, (userSide p).mem⟩ k tid (.resume s' tid k')) ∨
        (s' = p ∧ k' = k)))
    (hi : RseqCsIsolated tid k) : RseqCsIsolated tid k' := by
  obtain ⟨r, -, ⟨r', -, h⟩ | ⟨-, rfl⟩⟩ := hw
  · exact rseqCsIsolated_of_iso (iso_returnAs h) hi
  · exact hi

end CertiFFI.Generic.Card.LessThanBit
