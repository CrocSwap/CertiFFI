/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CT0Step
public import CertiFFI.Card.Rules.Release.TwoRun.LdpWord
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPub
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame

/-!
# `CTKernel.CT0KernelEnv`: concrete kernel `SLab` schedule and `CT0T6.ct0V_of_words` bridge (D2991)

Discharges all instruction-independent `CT0T6.ct0V_of_words` hypotheses ONCE for all 40 CT
kernel functions, parameterized by a per-step secret-GPR predicate `secGpr : Nat → Bool` and
a secret physical-byte predicate `sec : Nat → Prop`:

1. `kernelPub secGpr`: `pubBound` filtered to drop only secret GPRs (`secGpr i = true`);
   proves `kernelPub_bound`, `kernelPub_ok` (`CyclePubOK`), `kernelPub_pc`, `kernelPub_ctl`,
   `kernelPub_mono`, and `kernelPub_gpr`.
2. `kernelDLab`, `kernelELab`, `kernelLLab`: concrete `SLab` constructors with `WordCore`,
   `WalkBaseM r0`, and `EndCore`, proving `kernelD_obs` (`ObsKeep` frame for both `hfrR` and
   `hfrF`) and `kernelD_walk` (`WalkRegsEqHDE`).
3. `ct0ClaimV_of_kernelWords` and `ct0FnCert_of_kernelWords`: turn per-word `hdec`, `hok`,
   `hsee`, `hup`, `hprog` directly into `CT0ClaimV` and `CT0FnCert [t] (L 0) (L N)`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export.CT0AluCard
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.CT1Lift
open CertiFFI.Card.Walk.RegionRelLoop
open CertiFFI.Card.Walk.CT0Step
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore EndCore ObsKeep ctlReads)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound ct0V_of_words)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBaseM walkOff64 pinPS)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPub (ctl_cyc ctl_nogpr)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame (walkBaseM_obs)
set_option autoImplicit false

/-! ## 1. Parameterized public-register set `kernelPub` -/

/-- Keep every non-GPR location and every GPR `i` with `secGpr i = false`. -/
def kernelKeep (secGpr : Nat → Bool) : Loc → Bool
  | .gpr i => !secGpr i.val
  | _ => true

theorem kernelKeep_of_ne (secGpr : Nat → Bool) {l : Loc} (h : ∀ i, l ≠ .gpr i) :
    kernelKeep secGpr l = true := by
  cases l with
  | gpr i => exact absurd rfl (h i)
  | _ => rfl

/-- Public register locations at a kernel program point: `pubBound` (`cyclePubP ++ [InGuardedPage]`)
minus the secret GPRs selected by `secGpr`. -/
noncomputable def kernelPub (secGpr : Nat → Bool) : List Loc :=
  pubBound.filter (kernelKeep secGpr)

theorem kernelPub_bound (secGpr : Nat → Bool) :
    ∀ l ∈ kernelPub secGpr, l ∈ pubBound :=
  fun _ hl => (List.mem_filter.mp hl).1

theorem kernelPub_ok (secGpr : Nat → Bool) : CyclePubOK (kernelPub secGpr) :=
  cyclePubOK_filterP (kernelKeep secGpr) (fun _ h => kernelKeep_of_ne secGpr h)

theorem kernelPub_pc (secGpr : Nat → Bool) : Loc.field ._PC ∈ kernelPub secGpr :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩

theorem kernelPub_ctl (secGpr : Nat → Bool) :
    ∀ l ∈ ctlReads, l ∈ kernelPub secGpr :=
  fun l hl => List.mem_filter.mpr
    ⟨List.mem_append_left _ (ctl_cyc l hl), kernelKeep_of_ne secGpr (fun i e => ctl_nogpr i (e ▸ hl))⟩

theorem kernelPub_of_cyclePubE (secGpr : Nat → Bool) {l : Loc}
    (hl : l ∈ cyclePubE) (hng : ∀ i, l ≠ .gpr i) : l ∈ kernelPub secGpr :=
  List.mem_filter.mpr
    ⟨List.mem_append_left _ (cyclePub_sub_P _ hl), kernelKeep_of_ne secGpr hng⟩

theorem kernelPub_igp (secGpr : Nat → Bool) : Loc.bBool .InGuardedPage ∈ kernelPub secGpr :=
  List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

theorem kernelPub_mono {f₁ f₂ : Nat → Bool}
    (h : ∀ i, f₁ i = true → f₂ i = true) :
    ∀ l ∈ kernelPub f₂, l ∈ kernelPub f₁ := by
  intro l hl
  obtain ⟨hm, hk⟩ := List.mem_filter.mp hl
  refine List.mem_filter.mpr ⟨hm, ?_⟩
  cases l with
  | gpr i =>
    simp only [kernelKeep, Bool.not_eq_true'] at hk ⊢
    cases h1 : f₁ i.val with
    | false => rfl
    | true => exact absurd (h i.val h1) (by rw [hk]; decide)
  | _ => rfl

/-! ## 2. Concrete kernel `SLab` constructors and `WalkRegsEqHDE` -/

/-- Concrete `Lab` at a kernel program point with secret GPRs `secGpr` and secret PAs `sec`. -/
noncomputable def kernelLab (secGpr : Nat → Bool) (sec : Nat → Prop) : Lab :=
  { pub := kernelPub secGpr, pubMem := fun p => ¬ sec p, inv := fun _ => True }

/-- Boundary `SLab` at a kernel program point. -/
noncomputable def kernelLLab (secGpr : Nat → Bool) (sec : Nat → Prop)
    (LInv : State → Prop) : SLab :=
  { lab := kernelLab secGpr sec, sinv := LInv }

/-- Decode-start `SLab` at word `w` with walk baseline `r0` and extra invariant `DExtra`. -/
noncomputable def kernelDLab (secGpr : Nat → Bool) (sec : Nat → Prop)
    (w : BitVec 32) (r0 : Regs) (DExtra : State → Prop) : SLab :=
  { lab := kernelLab secGpr sec
    sinv := fun s => WordCore w s ∧ WalkBaseM r0 s ∧ DExtra s }

/-- Decode-end `SLab` matching `kernelLab secGpr' sec`. -/
noncomputable def kernelELab (secGpr' : Nat → Bool) (sec : Nat → Prop)
    (EExtra : State → Prop) : SLab :=
  { lab := kernelLab secGpr' sec
    sinv := fun s => EndCore s ∧ EExtra s }

theorem walkNonPub64_sub_walkOff64 :
    ∀ reg : Bank_BitVec_64,
      CertiFFI.Card.Rules.Release.TwoRun.walkNonPub64 reg = true → walkOff64 reg = true := by
  intro reg h
  cases reg <;> first | rfl | cases h

theorem walkNonPubEq_of_walkBaseM {r0 : Regs} {s : State} (h : WalkBaseM r0 s) :
    CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubEq r0 s.regs := by
  obtain ⟨h64, h128, h32a, h32b, h32c, hv1, hv2, hi1, hi2, hs1, hs2, hs3, hs4, hb, hps⟩ := h
  exact ⟨fun reg hr => (h64 reg (walkNonPub64_sub_walkOff64 reg hr)).symm,
    h128.symm, h32a.symm, h32b.symm, h32c.symm, hv1.symm, hv2.symm, hi1.symm, hi2.symm,
    hs1.symm, hs2.symm, hs3.symm, hs4.symm, hb.symm, hps.symm⟩

theorem kernelD_walk {secGpr : Nat → Bool} {sec : Nat → Prop} {w : BitVec 32} {r0 : Regs}
    {DExtra : State → Prop} {s s' : State}
    (h : SLow (kernelDLab secGpr sec w r0 DExtra) s s') :
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEqHDE s.regs s'.regs :=
  CertiFFI.Card.Rules.Release.TwoRun.walkRegsEqHDE_of_agree_debugOff
    h.1.regs
    (fun _ hl hng => kernelPub_of_cyclePubE secGpr hl hng)
    (kernelPub_igp secGpr)
    (CertiFFI.Card.Rules.Release.TwoRun.LdpWord.walkNonPubEq_of_base
      (walkNonPubEq_of_walkBaseM h.2.1.2.1)
      (walkNonPubEq_of_walkBaseM h.2.2.2.1))
    h.2.1.1.off h.2.2.1.off

/-! ## 3. Direct `CT0T6.ct0V_of_words` bridge -> `CT0ClaimV` and `CT0FnCert` -/

/-- Discharge all 14 boilerplate premises of `CT0T6.ct0V_of_words` for any `N`-word kernel
segment with monotonic secret-GPR schedule `secGpr` and `ObsKeep`-preserved `DExtra`. -/
theorem ct0ClaimV_of_kernelWords {N : Nat}
    (w : Nat → BitVec 32)
    (secGpr : Nat → Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs)
    (LInv DExtra EExtra : Nat → State → Prop)
    (hmono : ∀ k, k < N → ∀ i, secGpr k i = true → secGpr (k + 1) i = true)
    (hdec : ∀ k, k < N →
      SPairM eraseValue
        (kernelDLab (secGpr k) sec (w k) r0 (DExtra k))
        (kernelDLab (secGpr k) sec (w k) r0 (DExtra k))
        (kernelELab (secGpr (k + 1)) sec (EExtra k))
        Eq
        (__DecodeExecute (real := Rat) .__A64 (w k) : SailM Unit)
        (__DecodeExecute (real := Rat) .__A64 (w k)))
    (hok : ∀ k, k < N → ∀ s, (kernelDLab (secGpr k) sec (w k) r0 (DExtra k)).sinv s →
      ∃ t, (__DecodeExecute (real := Rat) .__A64 (w k) : SailM Unit) s = .ok () t)
    (hsee : ∀ k, k < N → ∀ s s',
      SLow (kernelLLab (secGpr k) sec (LInv k)) s s' →
      SLow (kernelDLab (secGpr k) sec (w k) r0 (DExtra k)) (seeReset s) (seeReset s') ∧
        FetchReady (fun p => ¬ sec p) (seeReset s) ∧
        FetchReady (fun p => ¬ sec p) (seeReset s'))
    (hup : ∀ k, k < N → ∀ s t, LInv k s → UserCycle Rat fullInventory s t → LInv (k + 1) t)
    (hprog : ∀ k, k < N → ∀ s, LInv k s → ∃ t, UserCycle Rat fullInventory s t)
    (hobs : ∀ k, k < N → ∀ s t, DExtra k s → ObsKeep s t → WordCore (w k) t → DExtra k t) :
    CT0ClaimV Rat fullInventory eraseValue
      (fun k => kernelLLab (secGpr k) sec (LInv k)) N := by
  refine (ct0ClaimV_iff).mpr ?_
  exact (ct0V_of_words (real := Rat) (inv := fullInventory)
    (L := fun k => kernelLLab (secGpr k) sec (LInv k))
    (D := fun k => kernelDLab (secGpr k) sec (w k) r0 (DExtra k))
    (E := fun k => kernelELab (secGpr (k + 1)) sec (EExtra k))
    (w := w) (N := N)
    hdec hok hsee hup hprog
    (fun _ _ => rfl)
    (fun k hk _ _ hlow =>
      ⟨fun l hl => hlow.regs l (kernelPub_mono (hmono k hk) l hl),
        hlow.choice, hlow.occ, hlow.mem, trivial, trivial⟩)
    (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ h => h.1)
    (fun _ _ _ h => h.1)
    (fun k hk s t hs hk' _ _ wc =>
      ⟨wc, walkBaseM_obs hk' hs.2.1, hobs k hk s t hs.2.2 hk' wc⟩)
    (fun k hk s t _ _ _ hs hk' _ _ _ _ wc =>
      ⟨wc, walkBaseM_obs hk' hs.2.1, hobs k hk s t hs.2.2 hk' wc⟩)
    (fun _ _ _ _ h => kernelD_walk h)
    (fun k _ => kernelPub_pc (secGpr k))
    (fun k _ => kernelPub_ok (secGpr k))
    (fun k _ => kernelPub_ok (secGpr (k + 1)))
    (fun k _ => kernelPub_ctl (secGpr k))
    (fun k _ => kernelPub_bound (secGpr k))
    (fun k _ => kernelPub_bound (secGpr k))).2


/-! ## 4. Determinism of `UserCycle` -> `LockstepCert` and `CT0FnCert` from `CT0ClaimV` -/

/-- `UserCycle` is functional in its post-state (`__TopLevel` is a deterministic `SailM` function). -/
theorem userCycle_det {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t₁ t₂ : State} (h1 : UserCycle real inv s t₁) (h2 : UserCycle real inv s t₂) :
    t₁ = t₂ := by
  have e := h1.1.symm.trans h2.1
  injection e

/-- Convert any 1-step `CT0ClaimV` into a 1-step `LockstepCert` using `userCycle_det`. -/
def lockstepCert_of_ct0ClaimV_one {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab}
    (hct0 : CT0ClaimV real inv er L 1) :
    LockstepCert real inv er (L 0) (L 1) := by
  refine LockstepCert.single ?_ ?_
  · intro s s' t hs hstep
    obtain ⟨t', hr', -, -⟩ := hct0 s s' t hs (RunG.succ hstep (RunG.zero t))
    cases hr' with
    | succ hstep' hr0 =>
      cases hr0
      exact ⟨t', hstep'⟩
  · intro s s' t t'' hs hstep hstep''
    obtain ⟨t', hr', hobs, hlow⟩ := hct0 s s' t hs (RunG.succ hstep (RunG.zero t))
    cases hr' with
    | succ hstep' hr0 =>
      cases hr0
      have heq : t' = t'' := userCycle_det hstep' hstep''
      subst heq
      exact ⟨hobs, hlow⟩

/-- Construct a 1-step `LockstepCert` for a single kernel word `w` directly via `CT0T6.ct0V_of_words`. -/
def lockstepCert_of_kernelStep
    (w : BitVec 32)
    (secGpr₀ secGpr₁ : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs)
    (LInv₀ LInv₁ DExtra EExtra : State → Prop)
    (hmono : ∀ i, secGpr₀ i = true → secGpr₁ i = true)
    (hdec : SPairM eraseValue
      (kernelDLab secGpr₀ sec w r0 DExtra)
      (kernelDLab secGpr₀ sec w r0 DExtra)
      (kernelELab secGpr₁ sec EExtra)
      Eq
      (__DecodeExecute (real := Rat) .__A64 w : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 w))
    (hok : ∀ s, (kernelDLab secGpr₀ sec w r0 DExtra).sinv s →
      ∃ t, (__DecodeExecute (real := Rat) .__A64 w : SailM Unit) s = .ok () t)
    (hsee : ∀ s s', SLow (kernelLLab secGpr₀ sec LInv₀) s s' →
      SLow (kernelDLab secGpr₀ sec w r0 DExtra) (seeReset s) (seeReset s') ∧
        FetchReady (fun p => ¬ sec p) (seeReset s) ∧
        FetchReady (fun p => ¬ sec p) (seeReset s'))
    (hup : ∀ s t, LInv₀ s → UserCycle Rat fullInventory s t → LInv₁ t)
    (hprog : ∀ s, LInv₀ s → ∃ t, UserCycle Rat fullInventory s t)
    (hobs : ∀ s t, DExtra s → ObsKeep s t → WordCore w t → DExtra t) :
    LockstepCert Rat fullInventory eraseValue
      (kernelLLab secGpr₀ sec LInv₀)
      (kernelLLab secGpr₁ sec LInv₁) := by
  have hct0 := ct0ClaimV_of_kernelWords (N := 1) (w := fun _ => w)
    (secGpr := fun k => if k = 0 then secGpr₀ else secGpr₁)
    (sec := sec) (r0 := r0)
    (LInv := fun k => if k = 0 then LInv₀ else LInv₁)
    (DExtra := fun _ => DExtra) (EExtra := fun _ => EExtra)
    (fun k hk => by cases k with | zero => exact hmono | succ _ => omega)
    (fun k hk => by cases k with | zero => exact hdec | succ _ => omega)
    (fun k hk => by cases k with | zero => exact hok | succ _ => omega)
    (fun k hk => by cases k with | zero => exact hsee | succ _ => omega)
    (fun k hk => by cases k with | zero => exact hup | succ _ => omega)
    (fun k hk => by cases k with | zero => exact hprog | succ _ => omega)
    (fun k hk => by cases k with | zero => exact hobs | succ _ => omega)
  exact lockstepCert_of_ct0ClaimV_one hct0

/-- Construct a concrete `CT0FnCert [t]` for any `N`-word straight-line kernel function directly
from per-word `hdec`/`hok`/`hsee`/`hup`/`hprog` via `lockstepCert_of_kernelStep`. -/
def ct0FnCert_of_kernelWords {t : Text} (hct1 : CT1ListingSpec t) (N : Nat)
    (secGpr : Nat → Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (LInv DExtra EExtra : Nat → State → Prop)
    (hmono : ∀ k, k < N → ∀ i, secGpr k i = true → secGpr (k + 1) i = true)
    (hdec : ∀ k, k < N →
      SPairM eraseValue
        (kernelDLab (secGpr k) sec (t.words k) r0 (DExtra k))
        (kernelDLab (secGpr k) sec (t.words k) r0 (DExtra k))
        (kernelELab (secGpr (k + 1)) sec (EExtra k))
        Eq
        (__DecodeExecute (real := Rat) .__A64 (t.words k) : SailM Unit)
        (__DecodeExecute (real := Rat) .__A64 (t.words k)))
    (hok : ∀ k, k < N → ∀ s, (kernelDLab (secGpr k) sec (t.words k) r0 (DExtra k)).sinv s →
      ∃ t', (__DecodeExecute (real := Rat) .__A64 (t.words k) : SailM Unit) s = .ok () t')
    (hsee : ∀ k, k < N → ∀ s s',
      SLow (kernelLLab (secGpr k) sec (LInv k)) s s' →
      SLow (kernelDLab (secGpr k) sec (t.words k) r0 (DExtra k)) (seeReset s) (seeReset s') ∧
        FetchReady (fun p => ¬ sec p) (seeReset s) ∧
        FetchReady (fun p => ¬ sec p) (seeReset s'))
    (hup : ∀ k, k < N → ∀ s u, LInv k s → UserCycle Rat fullInventory s u → LInv (k + 1) u)
    (hprog : ∀ k, k < N → ∀ s, LInv k s → ∃ u, UserCycle Rat fullInventory s u)
    (hobs : ∀ k, k < N → ∀ s u, DExtra k s → ObsKeep s u → WordCore (t.words k) u → DExtra k u) :
    CT0FnCert [t]
      (kernelLLab (secGpr 0) sec (LInv 0))
      (kernelLLab (secGpr N) sec (LInv N)) :=
  CT0FnCert.straightLeaf hct1 (fun k => kernelLLab (secGpr k) sec (LInv k)) N
    (fun k hk =>
      lockstepCert_of_kernelStep (t.words k) (secGpr k) (secGpr (k + 1)) sec r0
        (LInv k) (LInv (k + 1)) (DExtra k) (EExtra k)
        (hmono k hk) (hdec k hk) (hok k hk) (hsee k hk) (hup k hk) (hprog k hk) (hobs k hk))

/-- Single-run invariant indexed by the number of instructions already executed. -/
def reached (P : State → Prop) (k : Nat) (s : State) : Prop :=
  ∃ a, P a ∧ RunG (UserCycle Rat fullInventory) k a s

theorem reached_zero (P : State → Prop) : reached P 0 = P := by
  funext s
  apply propext
  constructor
  · rintro ⟨a, ha, h⟩
    cases h
    exact ha
  · exact fun h => ⟨s, h, .zero _⟩

private theorem extend_run {step : State → State → Prop} {n : Nat} {s t u : State}
    (h : RunG step n s t) (e : step t u) : RunG step (n+1) s u := by
  induction h with
  | zero => exact .succ e (.zero _)
  | succ x _ ih => exact .succ x (ih e)

theorem reached_up {P : State → Prop} {k : Nat} {s t : State}
    (h : reached P k s) (e : UserCycle Rat fullInventory s t) : reached P (k+1) t := by
  obtain ⟨a, ha, r⟩ := h
  exact ⟨a, ha, extend_run r e⟩

private theorem next_of_prefix {k n : Nat} {a s t : State}
    (x : RunG (UserCycle Rat fullInventory) k a s)
    (y : RunG (UserCycle Rat fullInventory) n a t) (lt : k < n) :
    ∃ u, UserCycle Rat fullInventory s u := by
  induction x generalizing n with
  | zero =>
    cases y with
    | zero => omega
    | succ h _ => exact ⟨_, h⟩
  | succ h _ ih =>
    cases y with
    | zero => omega
    | succ h' tail =>
      cases userCycle_det h h'
      exact ih tail (Nat.lt_of_succ_lt_succ lt)

theorem reached_progress {P : State → Prop} {n : Nat}
    (run : ∀ a, P a → ∃ t, RunG (UserCycle Rat fullInventory) n a t)
    (k : Nat) (hk : k < n) (s : State) (hs : reached P k s) :
    ∃ u, UserCycle Rat fullInventory s u := by
  obtain ⟨a, ha, x⟩ := hs
  obtain ⟨t, y⟩ := run a ha
  exact next_of_prefix x y hk

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
end
