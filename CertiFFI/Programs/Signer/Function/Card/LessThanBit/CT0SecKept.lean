/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Bridge.Release.Export.TwoRunSeeReset
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import CertiFFI.Card.Rules.Release.Export.CT0FetchScope

/-! # CT0 `SecKept`: limb PAs, code PAs, and `FetchReady` kept across a card body cycle

Proves `CT0Step.SecKept` for `LessThanBit` without extra hypotheses:
* `card_stepSafeW` advances `Inv k ∧ XView` to `Inv (k + 1) ∧ XView` and `_PC = base + 4 (k + 1)`;
* `SvebCycleTaken.cycle_taken` factors the cycle's memory change into two `TakenInv` hops
  (`seeReset s → sX → seeReset t`) keeping `cfgAt` everywhere;
* `takenInv_translate'` keeps walk read sets (`TablesPublic`) and maps every `.ok` PA at `t` back
  to `s` (`LimbPAs`, `CodePAs`);
* `Inv (k + 1) t` supplies `S3HypFullG` at `seeReset t`, and `CodePAs` at `k + 1` supplies
  `¬ sec (pa + i)` for `FetchReady (fun p => ¬ sec p) t`. -/

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid tc_sub)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0SecKept
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CT0Run CT0Scope CT0CenLocs

private theorem noEret : ∀ k : Nat, k < 34 → (words k).extractLsb' 12 20 ≠ eretTop := by decide

private theorem okResult_eq_some_alts {r : Translate.Result} {pa : Nat}
    {u : Option Translate.LeafUpdate} (h : Translate.okResult r = some (pa, u)) :
    ∃ attrs nG gp, r.alts = [{ outcome := .ok pa attrs nG gp, update := u }] := by
  -- by definitional reduction of `okResult` on constructors (no match-equation lemma: C-card,
  -- sve-v 03:12Z / boss D2450)
  obtain ⟨rd, lf, alts, rs⟩ := r
  rcases alts with _ | ⟨⟨o, upd⟩, _ | ⟨b, rest⟩⟩
  · have h0 : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
    cases h0
  · rcases o with ⟨pa', a, n, g⟩ | ⟨k, l⟩
    · have h' : (some (pa', upd) : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
      cases h'
      exact ⟨a, n, g, rfl⟩
    · have h0 : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
      cases h0
  · rcases o with ⟨pa', a, n, g⟩ | ⟨k, l⟩ <;>
    · have h0 : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa, u) := h
      cases h0

/-- Along two `TakenInv` hops keeping `cfgAt`, an `okResult` PA at the end equals any `okResult`
PA at the start. -/
private theorem pa_eq_of_taken2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s1 s2 s3 : State} {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    {pa1 pa3 : Nat} {u1 u3 : Option Translate.LeafUpdate}
    (t1 : Cycle.TakenInv s1 s2) (t2 : Cycle.TakenInv s2 s3)
    (hc1 : Translate.cfgAt s1 va = some c) (hc2 : Translate.cfgAt s2 va = some c)
    (hok1 : Translate.okResult (Translate.translate c (Translate.memOf s1) acc va) = some (pa1, u1))
    (hok3 : Translate.okResult (Translate.translate c (Translate.memOf s3) acc va) =
      some (pa3, u3)) :
    pa3 = pa1 := by
  obtain ⟨attrs3, nG3, gp3, halts3⟩ := okResult_eq_some_alts hok3
  have hm3 : { outcome := .ok pa3 attrs3 nG3 gp3, update := u3 } ∈
      (Translate.translate c (Translate.memOf s3) acc va).alts := by
    rw [halts3]; exact List.mem_cons_self
  obtain ⟨alt2, hm2, hout2⟩ :=
    (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' t2 hc2 acc).2
      _ hm3 pa3 attrs3 nG3 gp3 rfl
  obtain ⟨alt1, hm1, hout1⟩ :=
    (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' t1 hc1 acc).2
      alt2 hm2 pa3 attrs3 nG3 gp3 hout2
  obtain ⟨attrs1, nG1, gp1, halts1⟩ := okResult_eq_some_alts hok1
  rw [halts1, List.mem_singleton] at hm1
  subst hm1
  cases hout1
  rfl

private theorem cfgAt_fetchInstrRegs [IsaWitness.ModelIface.Step.StepFacts]
    (s : State) (va : BitVec 64) :
    Translate.cfgAt { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none }
      va = Translate.cfgAt s va := by
  have h1 : IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEq s.regs
      (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none) := by
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    intro reg hreg
    have hne : reg ≠ .__InstructionStep := by
      intro h; subst h; exact absurd hreg (by decide)
    simp only [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
      Register.BTypeCompatible, Regs.ref_Bool, RegMap.set, hne, if_false]
  exact (IsaWitness.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed
    (IsaWitness.ModelIface.Step.TwoRun.WalkCongr.walkRegsEqHDE_of_walkRegsEq h1) va).symm

private theorem aligned_add4 {pc : BitVec 64} (h : pc.toNat % 4 = 0) :
    (pc + 4#64).toNat % 4 = 0 := by
  have hmod : (pc + 4#64).toNat = (pc.toNat + 4) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  rw [hmod]
  omega

private theorem limbPAs_of_taken2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    -- instance binders, not package instances (C-card G2, sve-v 04:31Z)
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    {s sX t : State} {p : BitVec 64} {sec : Nat → Prop}
    (t1 : Cycle.TakenInv (seeReset s) sX)
    (c1 : ∀ va, Translate.cfgAt sX va = Translate.cfgAt (seeReset s) va)
    (t2 : Cycle.TakenInv sX (seeReset t))
    (c2 : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt (seeReset s) va)
    (hL : LimbPAs p sec s)
    (hread : ∀ i, i < 32 →
      (Translate.el0ReadByte? (seeReset t) (p + 8 + BitVec.ofNat 64 i)).isSome) :
    LimbPAs p sec t := by
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va :=
    fun va => (c2 va).trans (c1 va).symm
  have hL0 := limbPAs_seeReset hL
  intro i hi
  obtain ⟨hr_s, hn_s, hpa_s⟩ := hL0 i hi
  have hr_t : (Translate.el0ReadByte? t (p + 8 + BitVec.ofNat 64 i)).isSome := by
    have h := hread i hi
    rwa [IsaWitness.Release.Export.SvebM1b.el0_seeReset] at h
  have hn_t0 : IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t)
      (p + 8 + BitVec.ofNat 64 i) :=
    IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t1 c1 hn_s)
  have hn_t : IsaWitness.Release.Export.ReadReadyView.NormalLeaf t (p + 8 + BitVec.ofNat 64 i) := by
    intro c hc level a d tp hlf
    have hc' : Translate.cfgAt (seeReset t) (p + 8 + BitVec.ofNat 64 i) = some c := by
      rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
    exact hn_t0 c hc' level a d tp hlf
  refine ⟨hr_t, hn_t, ?_⟩
  intro c hc_t pa' u' hok_t
  have hc_t0 : Translate.cfgAt (seeReset t) (p + 8 + BitVec.ofNat 64 i) = some c := by
    rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  have hc_s0 : Translate.cfgAt (seeReset s) (p + 8 + BitVec.ofNat 64 i) = some c :=
    (c2 _).symm.trans hc_t0
  have hc_x : Translate.cfgAt sX (p + 8 + BitVec.ofNat 64 i) = some c := (c1 _).trans hc_s0
  rcases hok_s : Translate.okResult (Translate.translate c (Translate.memOf (seeReset s))
      { fetch := false, read := true, write := false, aligned := true }
      (p + 8 + BitVec.ofNat 64 i)) with _ | ⟨pa_s, u_s⟩
  · -- `readAt_of_view` (card export), not an unfold of `el0ReadByte?` (C-card, boss D2450)
    have hc_s0' : Translate.cfgAt (seeReset s) (p + 8#64 + BitVec.ofNat 64 i) = some c := hc_s0
    have hok_s' : Translate.okResult (Translate.translate c (Translate.memOf (seeReset s))
        { fetch := false, read := true, write := false, aligned := true }
        (p + 8#64 + BitVec.ofNat 64 i)) = none := hok_s
    obtain ⟨c', pa0, u0, hc', -, hok', -⟩ :=
      IsaWitness.Release.Export.ReadReadyView.readAt_of_view (al := true) hr_s
        (fun h => Bool.noConfusion h)
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc_s0')
    subst hcc
    have hn : (none : Option (Nat × Option Translate.LeafUpdate)) = some (pa0, u0) :=
      hok_s'.symm.trans hok'
    cases hn
  have hpa_eq : pa' = pa_s := pa_eq_of_taken2 t1 t2 hc_s0 hc_x hok_s hok_t
  rw [hpa_eq]
  exact hpa_s c hc_s0 pa_s u_s hok_s

private theorem codePAs_of_taken2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {s sX t : State} {base : BitVec 64} {sec : Nat → Prop}
    (t1 : Cycle.TakenInv (seeReset s) sX)
    (c1 : ∀ va, Translate.cfgAt sX va = Translate.cfgAt (seeReset s) va)
    (t2 : Cycle.TakenInv sX (seeReset t))
    (c2 : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt (seeReset s) va)
    (hCP : CodePAs base sec s)
    (hfp : ∀ j, j < 35 →
      (Translate.el0FetchPA? (seeReset s) (base + BitVec.ofNat 64 (4 * j))).isSome) :
    CodePAs base sec t := by
  intro j hj c hc_t pa' u' hok_t
  have hc_t0 : Translate.cfgAt (seeReset t) (base + BitVec.ofNat 64 (4 * j)) = some c := by
    rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  have hc_s0 : Translate.cfgAt (seeReset s) (base + BitVec.ofNat 64 (4 * j)) = some c :=
    (c2 _).symm.trans hc_t0
  have hc_s : Translate.cfgAt s (base + BitVec.ofNat 64 (4 * j)) = some c := by
    rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] at hc_s0
  have hc_x : Translate.cfgAt sX (base + BitVec.ofNat 64 (4 * j)) = some c := (c1 _).trans hc_s0
  have hfp_j := hfp j hj
  rcases hok_s : Translate.okResult (Translate.translate c (Translate.memOf (seeReset s))
      { fetch := true, read := false, write := false, aligned := true }
      (base + BitVec.ofNat 64 (4 * j))) with _ | ⟨pa_s, u_s⟩
  · unfold Translate.el0FetchPA? at hfp_j
    simp [hc_s0, hok_s] at hfp_j
  have hpa_eq : pa' = pa_s := pa_eq_of_taken2 t1 t2 hc_s0 hc_x hok_s hok_t
  rw [hpa_eq]
  exact hCP j hj c hc_s pa_s u_s hok_s

section SecKeptProof
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
/-- **`SecKept` for `LessThanBit`**, discharging the named input of `card_mid_step` and
`card_mid_start`. -/
theorem secKept (base pa pb : BitVec 64) (sec : Nat → Prop) :
    SecKept I hI (real := real) base pa pb sec := by
  intro k hk s t hpc hCI hLA hLB hFR hCP hc
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, rfl, rfl, hout, hx, hI', hX'⟩ := hCI
  have hav : ∀ j : Nat, j + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 (rebuildAvoid ++ btLocs) (words j) :=
    fun j hj => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all j hj)
  have hS := card_stepSafeW I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx hav
    (fun j hj => noEret j (by omega)) Words.invNoLs64_of_full
  obtain ⟨hp, -⟩ := bodyAll I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hI' hc
  have hpt : t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hp]; exact pc_next _ _ k hpc
  have ⟨hI2, hX2⟩ : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t := by
    obtain ⟨hLt, -⟩ := hS _ s t ⟨k, by omega, rfl⟩ hpc (Or.inl ⟨k, by omega, rfl, ⟨hI', hX'⟩⟩) hc
    rcases hLt with ⟨j', hj', hpj', hIj⟩ | ⟨hr, -⟩
    · rw [hpt] at hpj'
      have e := idx_inj (by omega) hj' hpj'
      subst e
      exact hIj
    · exact absurd ⟨k + 1, by omega, by rw [← hr, hpt]⟩ hout
  obtain ⟨cS, accS, sFS, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hI'.2
  have hav35 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) :=
    IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav k (by omega))
  obtain ⟨sX, t1, c1, t2, c2⟩ :=
    IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav35 hc
  have hLA' : LimbPAs g0.x0 sec t :=
    limbPAs_of_taken2 t1 c1 t2 c2 hLA fun i hi => by
      rw [(hX2.2.2.1 i hi).1]; rfl
  have hLB' : LimbPAs g0.x1 sec t :=
    limbPAs_of_taken2 t1 c1 t2 c2 hLB fun i hi => by
      rw [(hX2.2.2.2.1 i hi).1]; rfl
  have hCP' : CodePAs base sec t :=
    codePAs_of_taken2 t1 c1 t2 c2 hCP fun j hj => (hX'.1 j hj).2.2.2.2.1
  have hAl : t.regs._PC.toNat % 4 = 0 := by
    rw [hp]; exact aligned_add4 hFR.aligned
  have hAg := next_agree B hav35 hc
  have hfeat : ∀ f, featureAt t.regs f = featureAt s.regs f :=
    feat_keep I hI a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hI' hc
  have hreg : Translate.runVal (TranslationRegime EL0) t =
      Translate.runVal (TranslationRegime EL0) s :=
    regime_keep I hI a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t hI' hI2 hc
  obtain ⟨c20, acc20, H2, -⟩ := hI2.2
  have hFR' : FetchReady (fun p => ¬ sec p) t := by
    have htlb : Register.__tlb_enabled.get t.regs = false := by
      have h := congrArg (fun q : Regs => Register.__tlb_enabled.get q)
        (hAg (.bBool .__tlb_enabled) (tc_sub (.bBool .__tlb_enabled) (by decide +kernel)))
      simp only [Loc.copy, Register.__tlb_enabled, Regs.ref_Bool, seeReset] at h
      exact h.symm.trans hFR.tlbOff
    have hI_tr : Translate.InScope (seeReset t) (seeReset t).regs._PC acc20 c20 := by
      rcases H2.tr with ⟨hs, _, _⟩ | ⟨_, _, hs, _⟩ <;> exact hs
    have hI_t : Translate.InScope t t.regs._PC acc20 c20 := by
      have hsee : IsaWitness.ModelIface.Step.TwoRun.SeeIndep.SeeEq (seeReset t) t := by
        unfold IsaWitness.ModelIface.Step.TwoRun.SeeIndep.SeeEq
        rcases t with ⟨r, m, tg, e, o, x⟩
        simp only [seeReset, Register.SEE, Regs.ref_Int]
        congr 1; cases r
        simp only [Regs.mk.injEq, true_and, and_true]
        funext k; simp only [Sail.ConcurrencyInterfaceV1.RegMap.set_apply]; split <;> simp_all
      exact IsaWitness.ModelIface.Step.TwoRun.SeeIndep.inScope_seeEq hsee hI_tr
    refine {
      aligned := hAl
      a64 := H2.ready.aarch64
      legal := H2.hnoIllegal
      el0 := H2.ready.el0
      no32 := H2.ready.noAArch32Above
      secValid := H2.ready.securityEncoding
      nonSecure := by
        obtain ⟨hrme, hel3, hns1⟩ := H2.nonSecure
        have hrme' : featureAt t.regs .FEAT_RME = false := hrme
        have hel3' : Regime.haveEL t.regs EL3 = true := hel3
        have hns1' : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 := hns1
        simp [IsaWitness.Std.Mem.security0, hrme', hel3']; exact hns1'
      ssOff := H2.ready.cfg.debugOff.mdscr.1
      mdeOff := H2.ready.cfg.debugOff.mdscr.2
      hdeOff := by
        have h := IsaWitness.Release.TwoRun.edscr_hde_zero_of_debugOff_closed H2.ready.cfg.debugOff
        exact h
      tlbOff := htlb
      rmeOff := by rw [hfeat]; exact hFR.rmeOff
      lse2On := by rw [hfeat]; exact hFR.lse2On
      tables := by
        intro va c acc hc_t a ha i hi
        have hc_t1 : Translate.cfgAt t va = some c := by
          rwa [cfgAt_fetchInstrRegs] at hc_t
        have hc_t0 : Translate.cfgAt (seeReset t) va = some c := by
          rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
        have hc_s0 : Translate.cfgAt (seeReset s) va = some c := (c2 va).symm.trans hc_t0
        have hc_x : Translate.cfgAt sX va = some c := (c1 va).trans hc_s0
        have hc_s : Translate.cfgAt s va = some c := by
          rwa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] at hc_s0
        have hc_sN : Translate.cfgAt
            { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va =
            some c := (cfgAt_fetchInstrRegs s va).trans hc_s
        have ha' : a ∈ (Translate.translate c (Translate.memOf (seeReset t)) acc va).reads := ha
        rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hc_x acc,
            IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hc_s0 acc] at ha'
        exact hFR.tables va c acc hc_sN a ha' i hi
      inScope := by
        have hacc_t : ifetchAcc t = some acc20 := by
          have := H2.hacc
          rwa [IsaWitness.Release.TwoRun.ifetchAcc_seeReset] at this
        have hacc_eq : Translate.accessOf acc20 true = fetchAccess :=
          hSF.ifetchAcc_access H2.hacc
        have hty : acc20.acctype = .AccessType_IFETCH := by
          have h := congrArg Translate.Access.fetch hacc_eq
          simp only [Translate.accessOf, fetchAccess] at h
          cases hacc_t2 : acc20.acctype <;> rw [hacc_t2] at h <;>
            first | rfl | exact absurd h (by decide)
        have hI_tN : Translate.InScope
            { t with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs t.regs none }
            t.regs._PC acc20 c20 := by
          exact CertiFFI.Card.Rules.Release.Export.CT0FetchScope.inScope_fetchInstrRegs hI_t
        have hreg20 : c20.regime = .Regime_EL20 := by
          have hEL_s : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 := by
            obtain ⟨_, cS0, _, _, _, _, hrg, hIS0, _, _⟩ := hFR.inScope
            have hcs0 : Translate.cfgAt s s.regs._PC = some cS0 := by
              have := hIS0.cfg; rwa [cfgAt_fetchInstrRegs] at this
            obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hcs0
            rw [← hrg, hfc.regime]
          have hEL_t : Translate.runVal (TranslationRegime EL0) t = some .Regime_EL20 :=
            hreg.trans hEL_s
          have hc_t0 : Translate.cfgAt t t.regs._PC = some c20 := hI_t.cfg
          obtain ⟨_, hfc⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc_t0
          have h1 := hfc.regime
          rw [hEL_t] at h1
          exact Option.some.inj h1.symm
        have hfp_t : (Translate.el0FetchPA? (seeReset t) (seeReset t).regs._PC).isSome := by
          have := (hX2.1 (k + 1) (by omega)).2.2.2.2.1
          rwa [← hpt] at this
        have hc20_sr : Translate.cfgAt (seeReset t) (seeReset t).regs._PC = some c20 := hI_tr.cfg
        rcases hok : Translate.okResult (Translate.translate c20 (Translate.memOf t)
            fetchAccess t.regs._PC) with _ | ⟨pa2, upd2⟩
        · unfold Translate.el0FetchPA? at hfp_t
          simp [hc20_sr] at hfp_t
          change ((Translate.okResult (Translate.translate c20 (Translate.memOf t)
            fetchAccess t.regs._PC)).bind _).isSome = true at hfp_t
          rw [hok] at hfp_t; simp at hfp_t
        have hmapped : ∀ alt ∈ (Translate.translate c20 (Translate.memOf (seeReset t))
            (Translate.accessOf acc20 true) (seeReset t).regs._PC).alts,
            ∃ pa a g p, alt.outcome = .ok pa a g p ∧
              (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
              (∀ i < 4, ((Translate.applyUpdate c20.ee (seeReset t).mem alt.update).get?
                (pa + i)).isSome) := by
          rcases H2.tr with ⟨_, _, hAll⟩ | ⟨fk, lv, _, _, hFault⟩
          · exact hAll
          · exfalso
            obtain ⟨attrs, nG, gp, halts⟩ := okResult_eq_some_alts hok
            have hm : { outcome := .ok pa2 attrs nG gp, update := upd2 } ∈
                (Translate.translate c20 (Translate.memOf (seeReset t))
                  (Translate.accessOf acc20 true) (seeReset t).regs._PC).alts := by
              rw [hacc_eq]; show _ ∈ (Translate.translate c20 (Translate.memOf t)
                fetchAccess t.regs._PC).alts; rw [halts]; exact List.mem_cons_self
            have hf := hFault _ hm
            cases hf
        obtain ⟨attrs, nG, gp, halts⟩ := okResult_eq_some_alts hok
        have hm : { outcome := .ok pa2 attrs nG gp, update := upd2 } ∈
            (Translate.translate c20 (Translate.memOf (seeReset t))
              (Translate.accessOf acc20 true) (seeReset t).regs._PC).alts := by
          rw [hacc_eq]; show _ ∈ (Translate.translate c20 (Translate.memOf t)
            fetchAccess t.regs._PC).alts; rw [halts]; exact List.mem_cons_self
        obtain ⟨pa2', _, _, _, hout2, hmmio, _, hback⟩ := hmapped _ hm
        cases hout2
        have hpub : ∀ i < 4, ¬ sec (pa2 + i) := by
          have hc20_t : Translate.cfgAt t (base + BitVec.ofNat 64 (4 * (k + 1))) = some c20 := by
            rw [← hpt]; exact hI_t.cfg
          have hok' : Translate.okResult (Translate.translate c20 (Translate.memOf t)
              { fetch := true, read := false, write := false, aligned := true }
              (base + BitVec.ofNat 64 (4 * (k + 1)))) = some (pa2, upd2) := by
            rw [← hpt]; exact hok
          exact hCP' (k + 1) (by omega) c20 hc20_t pa2 upd2 hok'
        exact ⟨acc20, c20, pa2, upd2, hacc_t, hty, hreg20, hI_tN, hok, fun i hi =>
          ⟨hmmio i hi, hpub i hi, hback i hi⟩⟩
    }
  exact ⟨hLA', hLB', hFR', hCP'⟩

end SecKeptProof
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0SecKept
