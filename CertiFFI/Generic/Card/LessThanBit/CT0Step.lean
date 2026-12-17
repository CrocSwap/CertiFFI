module
public import CertiFFI.Generic.Card.LessThanBit.CT0Run
public import CertiFFI.Generic.Card.LessThanBit.CT0Scope
public import CertiFFI.Generic.Card.LessThanBit.Cen
public import CertiFFI.Generic.Card.LessThanBit.Cen4
public import CertiFFI.Generic.Card.LessThanBit.CT0Card
public import IsaWitness.Release.Export.SvebLdpAgree
public import IsaWitness.ModelIface.Step.Export.InterruptView
public import IsaWitness.Release.TwoRun.SeeResetPair
public import IsaWitness.Release.Export.TwoRunCycleKeep
public import IsaWitness.Release.Export.TwoRunLdpScope

/-! # CT0 O13a: one card body cycle keeps the card view, the walk baseline and `QuietPend`

`step_core`: from a card line state (`Inv k ∧ XView`, `k < 34`) with `WalkBase r0` and
`QuietPend`, a user cycle ends at the next line state (`card_stepSafeW`), with `WalkBase r0`
(census `Cen` + `walk_agree` + `walkBase_keep`) and `QuietPend` (`HCR_EL2` by the rebuild frame,
`__GIC_Pending` by `GicPendingMono`).

Named hypotheses (OPEN):
* `hEd`: the cycle keeps `_EDSCR` (statement fix pending with tworun: `WalkBase` should pin only
  the walk-read bits; every cycle's prefix sets `PipeAdv`);
* `hG4` in `step_core`: the cycle keeps `GICC_CTLR`, `SPESampleCounterPending/Valid`,
  `__GIC_Active` (in `Mem_read`'s OK frame). Discharged by `g4_all` (`Cen4` at the non-LDP words,
  btypenext's `SvebM1b.ldp_agreeR` at the LDP words); `step_core'` has only `hEd`.
  The rev 6.1 chain (`card_mid_*`, `WalkBaseM` without `EDSCR`) has no `hEd`. -/

@[expose] public section
set_option autoImplicit false

open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.LtbCt0Witness (stK regsK secK)
open CertiFFI.Generic.Card.LessThanBit.CT0Entry (limbA limbB)

namespace CertiFFI.Generic.Card.LessThanBit.CT0Step
open CertiFFI.Generic.Card.LessThanBit CT0Run CT0Scope CT0CenLocs

private theorem noEret : ∀ k : Nat, k < 34 → (words k).extractLsb' 12 20 ≠ eretTop := by decide

/-- The four `Mem_read` frame locations of `WalkBase`, kept from `s` to `t`. -/
def G4Kept (s t : State) : Prop :=
  t.regs.bank_BitVec_32 .GICC_CTLR = s.regs.bank_BitVec_32 .GICC_CTLR ∧
  t.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
    s.regs.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  t.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
    s.regs.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  t.regs.bank_Option_InterruptID .__GIC_Active = s.regs.bank_Option_InterruptID .__GIC_Active

/-- `G4Kept` from agreement on `g4Locs`. -/
theorem g4Kept_of_agree {s t : State} (h : Agree g4Locs s.regs t.regs) : G4Kept s t := by
  have g : ∀ l ∈ g4Locs, l.copy s.regs t.regs = t.regs := fun l hl => h l hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (fun q : Regs => q.bank_BitVec_32 .GICC_CTLR)
      (g (.bBitVec_32 .GICC_CTLR) (by decide))
    simp only [Loc.copy] at this; simpa using this.symm
  · have := congrArg (fun q : Regs => q.bank_Vector_Bool_32 .SPESampleCounterPending)
      (g (.bVector_Bool_32 .SPESampleCounterPending) (by decide))
    simp only [Loc.copy] at this; simpa using this.symm
  · have := congrArg (fun q : Regs => q.bank_Vector_Bool_32 .SPESampleCounterValid)
      (g (.bVector_Bool_32 .SPESampleCounterValid) (by decide))
    simp only [Loc.copy] at this; simpa using this.symm
  · have := congrArg (fun q : Regs => q.bank_Option_InterruptID .__GIC_Active) 
      (g (.bOption_InterruptID .__GIC_Active) (by decide))
    simp only [Loc.copy] at this; simpa using this.symm

/-- `WalkBase` gives `WalkBaseM`. -/
theorem walkBaseM_of {r0 : Regs} {s : State} (h : WalkBase r0 s) : WalkBaseM r0 s := by
  obtain ⟨h64, h128, -, hrest⟩ := h
  exact ⟨h64, h128, hrest⟩

/-- Only word 33 writes `x0`, and no word writes `x1`. -/
theorem step_x01 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (g : Rs) (h : k ≠ 33) :
    (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x0 = g.x0 ∧
      (step a0 a1 a2 a3 b0 b1 b2 b3 k g).x1 = g.x1 := by
  unfold step; split <;> simp_all

theorem run_x01 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) :
    ∀ k, k ≤ 33 → (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x0 = g0.x0 ∧
      (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k).x1 = g0.x1
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, h => by
    obtain ⟨e0, e1⟩ := run_x01 a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega)
    obtain ⟨f0, f1⟩ := step_x01 a0 a1 a2 a3 b0 b1 b2 b3 k (run a0 a1 a2 a3 b0 b1 b2 b3 g0 k)
      (by omega)
    exact ⟨f0.trans e0, f1.trans e1⟩

/-- `LimbPAs` across `seeReset` (it writes only `SEE`: `cfgAt` and memory are kept). -/
theorem limbPAs_seeReset [IsaWitness.ModelIface.Step.StepFacts] {p : BitVec 64}
    {sec : Nat → Prop} {u : State} (h : LimbPAs p sec u) : LimbPAs p sec (seeReset u) := by
  have hm : Translate.memOf (seeReset u) = Translate.memOf u := rfl
  have hmem : (seeReset u).mem = u.mem := rfl
  have hc := IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset u
  intro i hi
  obtain ⟨h1, h2, h3⟩ := h i hi
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Translate.el0ReadByte?, hc, hm, hmem] using h1
  · intro c hc'; rw [hc] at hc'; rw [hm]; exact h2 c hc'
  · intro c hc'; rw [hc] at hc'; rw [hm]; exact h3 c hc'

section Step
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
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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

set_option maxRecDepth 40000 in
/-- **One body cycle** (`k < 34`). -/
theorem step_core (a0 a1 a2 a3 b0 b1 b2 b3 base : BitVec 64) (g0 : Rs) (r0 : Regs)
    (hout : ¬ InLine base 35 g0.x30)
    (hx : g0.x30.toNat < 2 ^ 55)
    (k : Nat) (hk : k < 34) (s t : State)
    (hIX : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hW : WalkBase r0 s) (hq : QuietPend s.regs)
    (hc : UserCycle real Words.invNoLs64 s t)
    (hEd : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR)
    (hG4 : G4Kept s t) :
    t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
      (Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
        XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t) ∧
      WalkBase r0 t ∧ QuietPend t.regs := by
  have hav : ∀ j : Nat, j + 1 < 35 → FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs) (words j) :=
    fun j hj => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all j hj)
  have hS := card_stepSafeW I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx hav
    (fun j hj => noEret j (by omega)) Words.invNoLs64_of_full
  obtain ⟨hp, -⟩ := bodyAll I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hIX.1 hc
  have hpt : t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hp]; exact pc_next _ _ k hpc
  have hIt : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t := by
    obtain ⟨hLt, -⟩ := hS _ s t ⟨k, by omega, rfl⟩ hpc (Or.inl ⟨k, by omega, rfl, hIX⟩) hc
    rcases hLt with ⟨j', hj', hpj', hI'⟩ | ⟨hr, -⟩
    · rw [hpt] at hpj'
      have e := idx_inj (by omega) hj' hpj'
      subst e
      exact hI'
    · exact absurd ⟨k + 1, by omega, by rw [← hr, hpt]⟩ hout
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hIX.1.2
  have hcen : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs ++ walkLocs) (words k) :=
    Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Cen.cen_all k (by omega))
  have hag0 := walk_agree (als := rebuildAvoid ++ btLocs ++ walkLocs) B
    (fun l hl => List.mem_append_left (btLocs ++ walkLocs) (avoidLocs_sub l hl))
    (fun l hl => List.mem_append_right rebuildAvoid (List.mem_append_right btLocs hl)) hcen hc
  have hag : Agree walkLocs s.regs t.regs :=
    IsaWitness.Release.Export.CycleKeepsUser.agree_comp
      (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      have h : (walkLocs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
      simpa using List.all_eq_true.1 h l hl) s) hag0
  have hm0 := IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono
    (show InstrCycle real Words.invNoLs64 (seeReset s) t from hc)
  have hm : ArmFull.Register.__GIC_Pending.get t.regs = none ∨
      ArmFull.Register.__GIC_Pending.get t.regs = ArmFull.Register.__GIC_Pending.get s.regs := hm0
  have hGp := pending_keep hq hm
  obtain ⟨g1, g2, g3, g4⟩ := hG4
  refine ⟨hpt, hIt, walkBase_keep hW hag hEd g1 g2 g3 g4 hGp, ?_⟩
  have hav35 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) :=
    IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav k (by omega))
  have hagR := next_agree B hav35 hc
  obtain ⟨c0, acc0, H, -⟩ := hIX.1.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hagR
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get s.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  exact ⟨by rw [show ArmFull.Register.__GIC_Pending.get t.regs =
      ArmFull.Register.__GIC_Pending.get s.regs from hGp]; exact hq1, by rw [hh]; exact hq2⟩

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
/-- **`G4Kept` at every non-LDP word** (`Cen4`): the register words and the return word. -/
theorem g4_nonldp (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (hk : k < 35)
    (hn : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 12 ∧ k ≠ 15) (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hc : UserCycle real Words.invNoLs64 s t) : G4Kept s t := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hI'.2
  have hag0 : Agree g4Locs (seeReset s).regs t.regs := by
    by_cases h34 : k + 1 < 35
    · exact IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside
        (als := rebuildAvoid ++ btLocs ++ g4Locs)
        g4Locs_reach g4Locs_end B
        (fun l hl => List.mem_append_left (btLocs ++ g4Locs) (avoidLocs_sub l hl))
        (fun l hl => List.mem_append_right rebuildAvoid (List.mem_append_right btLocs hl))
        (Words.formAvoidsOkPL_sub Words.invNoLs64_sub
          (Cen4.cen4_reg k ⟨h34, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2⟩)) hc
    · have e : k = 34 := by omega
      subst e
      exact IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside
          (als := rebuildAvoid ++ g4Locs)
        g4Locs_reach g4Locs_end B
        (fun l hl => List.mem_append_left g4Locs (avoidLocs_sub l hl))
        (fun l hl => List.mem_append_right rebuildAvoid hl)
        (Words.formAvoidsOkPL_sub Words.invNoLs64_sub Cen4.cen4_ret) hc
  exact g4Kept_of_agree (IsaWitness.Release.Export.CycleKeepsUser.agree_comp
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      have h : (g4Locs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
      simpa using List.all_eq_true.1 h l hl) s) hag0)

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
include hCL hS4 hP hClean hDraws in
private theorem g4_ldp0 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 0 s)
    (hc : UserCycle real Words.invNoLs64 s t) : G4Kept s t := by
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI'
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS hc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  have ha := ldp_agreeR I hI hCL hS4 hP hClean hDraws H hc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) b0 b1 hsite hend
  have hag : Agree g4Locs (seeReset s).regs t.regs := fun l hl =>
    ha l (by revert l; decide +kernel) (by revert l; decide +kernel)
      (by revert l; decide +kernel) l (List.mem_singleton_self l)
  exact g4Kept_of_agree (IsaWitness.Release.Export.CycleKeepsUser.agree_comp
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      revert l; decide +kernel) s) hag)

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
include hCL hS4 hP hClean hDraws in
private theorem g4_ldp1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 1 s)
    (hc : UserCycle real Words.invNoLs64 s t) : G4Kept s t := by
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI'
  have hend := kit_hend_of (w := words 1) H hcs hWR hRS hc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  have ha := ldp_agreeR I hI hCL hS4 hP hClean hDraws H hc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) a0 a1 hsite hend
  have hag : Agree g4Locs (seeReset s).regs t.regs := fun l hl =>
    ha l (by revert l; decide +kernel) (by revert l; decide +kernel)
      (by revert l; decide +kernel) l (List.mem_singleton_self l)
  exact g4Kept_of_agree (IsaWitness.Release.Export.CycleKeepsUser.agree_comp
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      revert l; decide +kernel) s) hag)

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
include hCL hS4 hP hClean hDraws in
private theorem g4_ldp12 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 12 s)
    (hc : UserCycle real Words.invNoLs64 s t) : G4Kept s t := by
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI'
  have hend := kit_hend_of (w := words 12) H hcs hWR hRS hc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  have ha := ldp_agreeR I hI hCL hS4 hP hClean hDraws H hc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) a2 a3 hsite hend
  have hag : Agree g4Locs (seeReset s).regs t.regs := fun l hl =>
    ha l (by revert l; decide +kernel) (by revert l; decide +kernel)
      (by revert l; decide +kernel) l (List.mem_singleton_self l)
  exact g4Kept_of_agree (IsaWitness.Release.Export.CycleKeepsUser.agree_comp
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      revert l; decide +kernel) s) hag)

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
include hCL hS4 hP hClean hDraws in
private theorem g4_ldp15 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 15 s)
    (hc : UserCycle real Words.invNoLs64 s t) : G4Kept s t := by
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI'
  have hend := kit_hend_of (w := words 15) H hcs hWR hRS hc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  have ha := ldp_agreeR I hI hCL hS4 hP hClean hDraws H hc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (by decide +kernel) (by decide +kernel) b2 b3 hsite hend
  have hag : Agree g4Locs (seeReset s).regs t.regs := fun l hl =>
    ha l (by revert l; decide +kernel) (by revert l; decide +kernel)
      (by revert l; decide +kernel) l (List.mem_singleton_self l)
  exact g4Kept_of_agree (IsaWitness.Release.Export.CycleKeepsUser.agree_comp
    (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      revert l; decide +kernel) s) hag)

/-- **`G4Kept` at every word of the card.** -/
theorem g4_all (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (hk : k < 35)
    (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hc : UserCycle real Words.invNoLs64 s t) : G4Kept s t := by
  by_cases h0 : k = 0
  · subst h0; exact g4_ldp0 I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t hI' hc
  by_cases h1 : k = 1
  · subst h1; exact g4_ldp1 I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t hI' hc
  by_cases h12 : k = 12
  · subst h12; exact g4_ldp12 I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t hI' hc
  by_cases h15 : k = 15
  · subst h15; exact g4_ldp15 I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t hI' hc
  exact g4_nonldp I hI a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk ⟨h0, h1, h12, h15⟩ s t hI' hc

/-- **One body cycle**, `G4Kept` discharged (`g4_all`): the one named input is `hEd`. -/
theorem step_core' (a0 a1 a2 a3 b0 b1 b2 b3 base : BitVec 64) (g0 : Rs) (r0 : Regs)
    (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (k : Nat) (hk : k < 34) (s t : State)
    (hIX : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hW : WalkBase r0 s) (hq : QuietPend s.regs)
    (hc : UserCycle real Words.invNoLs64 s t)
    (hEd : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR) :
    t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
      (Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
        XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t) ∧
      WalkBase r0 t ∧ QuietPend t.regs :=
  step_core I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base g0 r0 hout hx k hk s t
    hIX hpc hW hq hc hEd
    (g4_all I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hIX.1 hc)

set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
/-- **The return cycle** (word 34, `RET x30`): from the card invariant at 34, a user cycle ends at
`PC = x30` (the entry link register) with the GPR file unchanged. No scope is needed after it
(`ltbLab 35`'s label only). -/
theorem ret_core (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 34 s)
    (hc : UserCycle real Words.invNoLs64 s t) :
    t.regs._PC = s.regs.gpr[30] ∧ t.regs.gpr = s.regs.gpr := by
  obtain ⟨-, c0, acc, H, hcs, hWR, hRS, hf, hel, ⟨hreach, hlow⟩, -⟩ := hI'
  have hend := kit_hend_of (w := words 34) H hcs hWR hRS hc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨hp, hg, -⟩ := IsaWitness.Release.Export.SvebM1b.ret_gpr_KR I hI hCL hS4 hP hClean
    hDraws H hc _ hf (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hend
  exact ⟨hp, hg⟩

set_option maxRecDepth 40000 in
/-- `step_core` at rev 6.1's `WalkBaseM` (no `EDSCR`): no `hEd`. -/
theorem step_coreM (a0 a1 a2 a3 b0 b1 b2 b3 base : BitVec 64) (g0 : Rs) (r0 : Regs)
    (hout : ¬ InLine base 35 g0.x30)
    (hx : g0.x30.toNat < 2 ^ 55)
    (k : Nat) (hk : k < 34) (s t : State)
    (hIX : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hW : WalkBaseM r0 s) (hq : QuietPend s.regs)
    (hc : UserCycle real Words.invNoLs64 s t)
    (hG4 : G4Kept s t) :
    t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
      (Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
        XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t) ∧
      WalkBaseM r0 t ∧ QuietPend t.regs := by
  have hav : ∀ j : Nat, j + 1 < 35 → FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs) (words j) :=
    fun j hj => Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all j hj)
  have hS := card_stepSafeW I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx hav
    (fun j hj => noEret j (by omega)) Words.invNoLs64_of_full
  obtain ⟨hp, -⟩ := bodyAll I hI Words.invNoLs64 hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hIX.1 hc
  have hpt : t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hp]; exact pc_next _ _ k hpc
  have hIt : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t := by
    obtain ⟨hLt, -⟩ := hS _ s t ⟨k, by omega, rfl⟩ hpc (Or.inl ⟨k, by omega, rfl, hIX⟩) hc
    rcases hLt with ⟨j', hj', hpj', hI'⟩ | ⟨hr, -⟩
    · rw [hpt] at hpj'
      have e := idx_inj (by omega) hj' hpj'
      subst e
      exact hI'
    · exact absurd ⟨k + 1, by omega, by rw [← hr, hpt]⟩ hout
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hIX.1.2
  have hcen : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64
      (rebuildAvoid ++ btLocs ++ walkLocs) (words k) :=
    Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Cen.cen_all k (by omega))
  have hag0 := walk_agree (als := rebuildAvoid ++ btLocs ++ walkLocs) B
    (fun l hl => List.mem_append_left (btLocs ++ walkLocs) (avoidLocs_sub l hl))
    (fun l hl => List.mem_append_right rebuildAvoid (List.mem_append_right btLocs hl)) hcen hc
  have hag : Agree walkLocs s.regs t.regs :=
    IsaWitness.Release.Export.CycleKeepsUser.agree_comp
      (IsaWitness.Release.Export.CycleKeepsUser.agree_seeReset (fun l hl => by
      have h : (walkLocs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
      simpa using List.all_eq_true.1 h l hl) s) hag0
  have hm0 := IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono
    (show InstrCycle real Words.invNoLs64 (seeReset s) t from hc)
  have hm : ArmFull.Register.__GIC_Pending.get t.regs = none ∨
      ArmFull.Register.__GIC_Pending.get t.regs = ArmFull.Register.__GIC_Pending.get s.regs := hm0
  have hGp := pending_keep hq hm
  obtain ⟨g1, g2, g3, g4⟩ := hG4
  refine ⟨hpt, hIt, walkBaseM_keep hW hag g1 g2 g3 g4 hGp, ?_⟩
  have hav35 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) :=
    IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav k (by omega))
  have hagR := next_agree B hav35 hc
  obtain ⟨c0, acc0, H, -⟩ := hIX.1.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hagR
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get s.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  exact ⟨by rw [show ArmFull.Register.__GIC_Pending.get t.regs =
      ArmFull.Register.__GIC_Pending.get s.regs from hGp]; exact hq1, by rw [hh]; exact hq2⟩

/-- `step_coreM` with `G4Kept` discharged (`g4_all`). -/
theorem step_coreM' (a0 a1 a2 a3 b0 b1 b2 b3 base : BitVec 64) (g0 : Rs) (r0 : Regs)
    (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (k : Nat) (hk : k < 34) (s t : State)
    (hIX : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hW : WalkBaseM r0 s) (hq : QuietPend s.regs)
    (hc : UserCycle real Words.invNoLs64 s t) :
    t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
      (Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t ∧
        XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t) ∧
      WalkBaseM r0 t ∧ QuietPend t.regs :=
  step_coreM I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base g0 r0 hout hx k hk s t
    hIX hpc hW hq hc
    (g4_all I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hIX.1 hc)

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
/-- **Feature bits across a card cycle** (the rebuild frame keeps `FeatureImpl`). -/
theorem feat_keep (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (hk : k < 35)
    (s t : State)
    (hI' : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hc : UserCycle real Words.invNoLs64 s t) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hI'.2
  have hav35 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) := by
    by_cases h34 : k + 1 < 35
    · exact IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
        (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k h34))
    · have e : k = 34 := by omega
      subst e
      exact Words.formAvoidsOkPL_sub Words.invNoLs64_sub Hav.hav_ret
  exact IsaWitness.Release.Export.TwoRunCycleKeep.feat_keep B hav35 hc f

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
set_option maxRecDepth 40000 in
/-- **The EL0 translation regime across a card body cycle** (the rebuild frame keeps the
translation controls; `seeReset` touches only `SEE`). -/
theorem regime_keep (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (hk : k < 34)
    (s t : State)
    (hIs : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hIt : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1) t)
    (hc : UserCycle real Words.invNoLs64 s t) :
    Translate.runVal (TranslationRegime EL0) t = Translate.runVal (TranslationRegime EL0) s := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hIs.2
  have hav35 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) :=
    IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
      (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k (by omega)))
  refine IsaWitness.Release.Export.TwoRunCycleKeep.regime_keep B hav35 hc ?_
  obtain ⟨c0, acc0, H, -⟩ := hIt.2
  rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- **The last-decoded encoding after a card body cycle** is `A64`, so not `T16` (CT0 rev 6.4
`LdpEnv`): `userMid` latches `A64`; the word avoids `rebuildAvoid ∋ __ThisInstrEnc`; the end frame
misses it (`CT0Scope.enc_a64`). -/
theorem enc_keep (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (hk : k < 34)
    (s t : State)
    (hIs : Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hc : UserCycle real Words.invNoLs64 s t) : t.regs.«__ThisInstrEnc» ≠ .__T16 := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3
    k s hIs.2
  have hav35 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words k) :=
    IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
      (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all k (by omega)))
  rw [IsaWitness.Release.Export.TwoRunCycleKeep.enc_a64 B hav35 hc]
  intro h; cases h

/-- **`SecKept`** (tworun rev 6.3; the named obligation, launch-1's translation-keep): across a
card body cycle from word `k`'s PC with the card invariant, the limb PAs stay in `sec`, every code
word's fetch PA stays outside `sec`, and the fetch at the next PC is ready. -/
def SecKept (base pa pb : BitVec 64) (sec : Nat → Prop) : Prop :=
  ∀ k, k < 34 → ∀ s t : State, s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
    CardInv I hI (real := real) base pa pb k s →
    LimbPAs pa sec s → LimbPAs pb sec s → FetchReady (fun p => ¬ sec p) s → CodePAs base sec s →
    UserCycle real Words.invNoLs64 s t →
    LimbPAs pa sec t ∧ LimbPAs pb sec t ∧ FetchReady (fun p => ¬ sec p) t ∧ CodePAs base sec t

/-- **O13a body (rev 6.3 form)**: `CardMid k → CardMid (k+1)` across a user cycle, `k < 34`;
the one named input is `SecKept`. -/
theorem card_mid_step (base pa pb : BitVec 64) (r0 : Regs) (sec : Nat → Prop)
    (hSec : SecKept I hI (real := real) base pa pb sec)
    (k : Nat) (hk : k < 34)
    (s t : State) (hM : CardMid I hI (real := real) base pa pb r0 sec k s)
    (hc : UserCycle real Words.invNoLs64 s t) :
    CardMid I hI (real := real) base pa pb r0 sec (k + 1) t := by
  obtain ⟨hpc, hCI, hW, hq, hLA, hLB, hFR, hCP, hgcs, hicn, hreg, -, -⟩ := hM
  obtain ⟨hLA', hLB', hFR', hCP'⟩ := hSec k hk s t hpc hCI hLA hLB hFR hCP hc
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, h0, h1, hout, hx, hI', hX⟩ := hCI
  subst h0 h1
  have hf := feat_keep I hI a0 a1 a2 a3 b0 b1 b2 b3 g0 k (by omega) s t hI' hc
  obtain ⟨hpt, ⟨hI2, hX2⟩, hW2, hq2⟩ := step_coreM' I hI hCL hS4 hP hClean hDraws
    a0 a1 a2 a3 b0 b1 b2 b3 base g0 r0 hout hx k hk s t ⟨hI', hX⟩ hpc hW hq hc
  have hr := regime_keep I hI a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t hI' hI2 hc
  have hEnc' := enc_keep I hI a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t hI' hc
  obtain ⟨c0, acc0, H2, -⟩ := hI2.2
  exact ⟨hpt, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, rfl, rfl, hout, hx, hI2, hX2⟩, hW2, hq2,
    hLA', hLB', hFR', hCP', by rw [hf]; exact hgcs, by rw [hf]; exact hicn,
    hr.trans hreg, H2.syncCfg.2.2, hEnc'⟩

set_option linter.unusedSectionVars false in
/-- **O13a return (rev 6 form)**: from `CardMid 34`, the RET cycle ends at `PC = s.gpr[30]`. -/
theorem card_mid_ret (base pa pb : BitVec 64) (r0 : Regs) (sec : Nat → Prop) (s t : State)
    (hM : CardMid I hI (real := real) base pa pb r0 sec 34 s)
    (hc : UserCycle real Words.invNoLs64 s t) : t.regs._PC = s.regs.gpr[30] := by
  obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', -⟩, -⟩ := hM
  exact (ret_core I hI hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t hI' hc).1

/-- **O13a start (rev 6.3 form)**: from the entry scope `LtbScope 0` and the card entry
(`CardInv 0 ∧ CodePAs`), the first cycle ends in `CardMid 1`; the one named input is `SecKept`. -/
theorem card_mid_start (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    (hSec : SecKept I hI (real := real) base pa pb sec) (s t : State)
    (hL : LtbScope base pa pb sec r0 0 s)
    (hE : CardEntryC I hI (real := real) base pa pb sec s)
    (hc : UserCycle real Words.invNoLs64 s t) :
    CardMid I hI (real := real) base pa pb r0 sec 1 t := by
  obtain ⟨hpc, -, hW, -, hLA, hLB, -, -, -, hq, -, -, -, hFR, hPI, hicn⟩ := hL
  exact card_mid_step I hI hCL hS4 hP hClean hDraws base pa pb r0 sec hSec 0 (by omega)
    s t
    ⟨hpc, hE.1, walkBaseM_of hW, hq, hLA, hLB, hFR, hE.2.1, hPI.2, hicn, hE.2.2.1⟩ hc

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- **O3C single-state half, the `sec`-free conjuncts** (tworun's `cardMid_stepStart`): from
`CardMid k u`, at `seeReset u`: the code image, the walk baseline, `Debug.Off`, `UserCtx`, NMI and
TME off, `BttNotReset`, `EdesrZero`, `QuietPend`, `BTYPE = 0`, and each limb byte readable at a
normal leaf (`LimbPAs` without its `sec` conjunct), with `x0 = pa ∧ x1 = pb` before word 2. -/
theorem cardMid_core_partial (base pa pb : BitVec 64) (r0 : Regs) (sec : Nat → Prop) (k : Nat)
    (u : State) (hM : CardMid I hI (real := real) base pa pb r0 sec k u) :
    CodeImage base (seeReset u) ∧ WalkBaseM r0 (seeReset u) ∧
      Debug.Off (seeReset u) ∧ Debug.UserCtx (seeReset u) ∧
      featureAt (seeReset u).regs .FEAT_NMI = false ∧
      featureAt (seeReset u).regs .FEAT_TME = false ∧
      BttNotReset (seeReset u).regs ∧ EdesrZero (seeReset u).regs ∧
      QuietPend (seeReset u).regs ∧ (seeReset u).regs.PSTATE.BTYPE = 0#2 ∧
      (∀ i, i < 32 → (Translate.el0ReadByte? (seeReset u) (pa + 8 + BitVec.ofNat 64 i)).isSome ∧
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset u)
          (pa + 8 + BitVec.ofNat 64 i)) ∧
      (∀ i, i < 32 → (Translate.el0ReadByte? (seeReset u) (pb + 8 + BitVec.ofNat 64 i)).isSome ∧
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset u)
          (pb + 8 + BitVec.ofNat 64 i)) := by
  obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', hX⟩, hW, hq, -⟩ := hM
  obtain ⟨c0, acc, H, -, -, -, -, -, -, hst⟩ := hI'.2
  obtain ⟨hcode, -, hA, hB, -⟩ := hX
  obtain ⟨-, hnmi, htme, -⟩ := H.intCfg
  refine ⟨hcode, hW, H.ready.cfg.debugOff,
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
      H.ready.aa64el0, H.ready.census.pmuCounters⟩, hnmi, htme, H.hnoReset,
    H.ready.cfg.cycleReady.edesrZero, hq, hst.2.2.2.2.2.2.2.2, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨e, hn⟩ := hA i hi; exact ⟨by rw [e]; rfl, hn⟩
  · obtain ⟨e, hn⟩ := hB i hi; exact ⟨by rw [e]; rfl, hn⟩

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- The argument registers before word 33 (only word 33 writes `x0`; nothing writes `x1`). -/
theorem cardMid_args (base pa pb : BitVec 64) (r0 : Regs) (sec : Nat → Prop) (k : Nat)
    (u : State) (hM : CardMid I hI (real := real) base pa pb r0 sec k u) (hk : k ≤ 33) :
    (seeReset u).regs.gpr[0] = pa ∧ (seeReset u).regs.gpr[1] = pb := by
  obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, h0, h1, -, -, hI', -⟩, -⟩ := hM
  obtain ⟨e0, e1⟩ := run_x01 a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk
  have t0 := congrArg Rs.x0 hI'.1
  have t1 := congrArg Rs.x1 hI'.1
  exact ⟨(t0.trans e0).trans h0, (t1.trans e1).trans h1⟩


omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- **O3C single-state half (`cardMid_stepStart`, tworun rev 6.5)**: from `CardMid k u`, CT0's
per-word step-start scope `LtbCoreM` at `seeReset u` (with `EmulatorTerminationOff` from `Ready`'s
`CycleReady`), the argument registers before word 33, and the start-only `FetchReady (¬ sec)` of
`ltbS0` (moved by `Release.TwoRun.fetchReady_seeReset`). -/
theorem cardMid_stepStart [IsaWitness.ModelIface.Step.StepFacts] (base pa pb : BitVec 64)
    (r0 : Regs) (sec : Nat → Prop) (k : Nat) (u : State)
    (hM : CardMid I hI (real := real) base pa pb r0 sec k u) :
    LtbCoreM base pa pb sec r0 (seeReset u) ∧
      (k ≤ 33 → (seeReset u).regs.gpr[0] = pa ∧ (seeReset u).regs.gpr[1] = pb) ∧
      FetchReady (fun p => ¬ sec p) (seeReset u) := by
  obtain ⟨hcode, hW, hOff, hCtx, hnmi, htme, hbtt, hed, hq, hbt, -, -⟩ :=
    cardMid_core_partial I hI base pa pb r0 sec k u hM
  have hargs := fun hk => cardMid_args I hI base pa pb r0 sec k u hM hk
  have hemu : IsaWitness.Std.EmulatorTerminationOff (seeReset u).regs := by
    obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', -⟩, -⟩ := hM
    obtain ⟨c0, acc, H, -⟩ := hI'.2
    exact H.ready.cfg.cycleReady.emulatorOff
  obtain ⟨-, -, -, -, hLA, hLB, hFR, -, hgcs, hicn, -⟩ := hM
  exact ⟨⟨hcode, hW, limbPAs_seeReset hLA, limbPAs_seeReset hLB, hOff, hCtx, hnmi, hq, htme,
    hbtt, hed, ⟨hbt, hgcs⟩, hicn, hemu⟩, hargs,
    IsaWitness.Release.TwoRun.fetchReady_seeReset hFR⟩

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- **(4b) `cardMid_ldpScope`**: the LDP read scope of an 8-aligned 16-byte `va` in range at a
word's step start (CT0 rev 6.4 `LdpScope (¬ sec) va (seeReset u)`). -/
theorem cardMid_ldpScope [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] (base pa pb : BitVec 64)
    (r0 : Regs) (sec : Nat → Prop) (k : Nat) (u : State)
    (hM : CardMid I hI (real := real) base pa pb r0 sec k u)
    (va : BitVec 64) (hal : va.toNat % 8 = 0) (hn : va.toNat + 16 ≤ 2 ^ 55) :
    IsaWitness.Release.TwoRun.LdpScope.LdpScope (fun p => ¬ sec p) va (seeReset u) := by
  obtain ⟨-, -, hFR⟩ := cardMid_stepStart I hI base pa pb r0 sec k u hM
  obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', -⟩, -, -, -, -, -, -, -, -,
    hEnv⟩ := hM
  obtain ⟨c0, acc, H, -⟩ := hI'.2
  exact IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready hFR H hEnv.2.2 va hal hn

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- **`cardMid_ldpScope` at the four LDP addresses** (`x + off` for `x ∈ {pa, pb}`,
`off ∈ {8, 24}`: words 0, 1, 12, 15 read `pb + 8`, `pa + 8`, `pa + 24`, `pb + 24`), with the bounds
from `XView` and the limb arrays' 8-alignment from `CardEntryC`. -/
theorem cardMid_ldpScope_limb [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] (base pa pb : BitVec 64)
    (r0 : Regs) (sec : Nat → Prop) (k : Nat) (u : State)
    (hM : CardMid I hI (real := real) base pa pb r0 sec k u)
    (hpa : pa.toNat % 8 = 0) (hpb : pb.toNat % 8 = 0) (x : BitVec 64) (hx : x = pa ∨ x = pb)
    (off : Nat) (hoff : off = 8 ∨ off = 24) :
    IsaWitness.Release.TwoRun.LdpScope.LdpScope (fun p => ¬ sec p) (x + BitVec.ofNat 64 off)
      (seeReset u) := by
  have hb : x.toNat % 8 = 0 ∧ x.toNat + 40 ≤ 2 ^ 55 := by
    obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, -, hX⟩, -⟩ := hM
    rcases hx with rfl | rfl
    · exact ⟨hpa, hX.2.2.2.2.1⟩
    · exact ⟨hpb, hX.2.2.2.2.2.1⟩
  have e : (x + BitVec.ofNat 64 off).toNat = x.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hoff with rfl | rfl <;> omega
  exact cardMid_ldpScope I hI base pa pb r0 sec k u hM _
    (by rw [e]; rcases hoff with rfl | rfl <;> omega)
    (by rw [e]; rcases hoff with rfl | rfl <;> omega)

omit hCL hS4 hP hClean hDraws in
set_option linter.unusedSectionVars false in
/-- **The decode rules' extra step-start facts** (btypenext, for `UserReady f` and the LDP's
`ReadDescDisjoint`): `ImplementationParametersWellFormed`, `CensusReady` (from `Ready`'s
`UserReadyCycle`) and `ReadDescDisjoint` (from `XView`) at `seeReset u`. -/
theorem cardMid_readyExtras (base pa pb : BitVec 64) (r0 : Regs) (sec : Nat → Prop) (k : Nat)
    (u : State) (hM : CardMid I hI (real := real) base pa pb r0 sec k u) :
    IsaWitness.Std.ImplementationParametersWellFormed (seeReset u).regs ∧
      IsaWitness.Std.CensusReady (seeReset u).regs ∧
      IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset u) := by
  obtain ⟨-, ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', hX⟩, -⟩ := hM
  obtain ⟨c0, acc, H, -⟩ := hI'.2
  exact ⟨H.ready.implementationParameters, H.ready.census, hX.2.1⟩

end Step

end CertiFFI.Generic.Card.LessThanBit.CT0Step
