module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFinal
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Body
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Progress
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit

Function card (D1746 M1b, B2): a 35-instruction straight-line EL0 body (`Defs.words`: four LDP
pair loads of two 4-limb objects, constant-time borrow arithmetic, LSR #63, RET). From the entry
(PC = `base`), a run of user cycles (`UserCycle`, the D306 SEE reset) reaches X30, and X0 is the
body's `flow` of the two objects' limbs (`a0..a3`, `b0..b3`); in spec terms (`lessThanBit a b`)
by `CertiFFI.Programs.Signer.Function.LessThanBit.x0_spec`.

Proved here: the register semantics of every instruction from the model
(`Release.Export.SvebCardKit`: register-form, LDP, RET steps over `InstrFrame.endFp`), the
straight-line run (region, rank, `line_entryToReturn`) and the value (`result`).

OPEN (not claimed, D1772.2): hypotheses of `card`:
* `h0`: the entry bundle `Ready 0 (seeReset s)`; `hRebuild`: `Ready (k + 1)` at the next state.
  Card v2 (`Rebuild.lean`): `Ready k` carries `StartX` (with the S3 fields it is exactly
  `S3Rebuild.Start`), and `card_stepSafeR` (Rebuild.lean) DISCHARGES `hRebuild` by `s3RebuildFull` (IsaWitness
  main; needs a pin >= the S3RebuildMem land) from three per-index inputs: `hav` (the word's
  `FormAvoidsOkPL ... rebuildAvoid`: a per-word decide at the concrete inventory), `hN` (the
  next word's `NextWordFacts`: code bytes at the PC, the ifetch translation with `oaBits < 56`,
  alignment, word exclusions) and `hS` (the next `Site`).
  Their parts and owners:
  - the S3 bundle (S3HypFullG, CfgScope, WitnessedRetry, S3RunScope) and EL0 across cycles: S3Rebuild
    (l6-prove; CycleKeepsUserSplitPL covers the ALU cycles only, the LDP and RET cycles need a
    separate CycleReadyKept route, reviewer-2 MED-1);
  - the fetched word, as determinism (any fetch at the PC returns `words k`): hfw_of_codeAt
    (landed) from CodeAt (CertiFFI.Card.OS.Standard.abiView s);
  - LDP sites (landed: `SvebSiteMem.ldp_readReady` gives the Site's ReadReady clause as stated,
    `SvebSiteMem.site_mem` gives bigEnd = false and FEAT_LSE2, `SvebSiteFrame.ldp_value_of_view`
    the value binding); their remaining inputs per LDP word: the 16 bytes EL0-readable at the
    cycle start, NormalLeaf per byte (D-NORMALLEAF), ReadDescDisjoint (D-READDESCDISJ) and
    address + 16 <= 2^55; not yet wired into a Site construction lemma;
  - RET: `SvebRetArm.ret_arm` / `ret_gpr_K` (IsaWitness main e6c9feee2) need only no BTI fault;
    Site 34 no longer carries RetReady (DO NOT CITE: its all-registers-kept profile clause is
    likely unsatisfiable, surge 093104Z); X30 < 2^55 (an entry value fact);
  - BTI: `SvebSiteMem.site_bti` gives no BTI fault from PSTATE.BTYPE = 0 at the cycle start.
    For k > 0 the previous ALU step clears BTYPE. For k = 0 it is a CALLER premise (reviewer-2
    MED-1): entry by a direct BL (BTYPE = 0), or the code page is not BTI-guarded. An indirect
    call (BLR through a function pointer) into a guarded page sets BTYPE = 0b10 and is NOT covered
    by this card.
* M1a's open items carried here: (b) the memory ok-path frames for the LDP cycles, (c) RET's
  `gcsPop` (no CallFootprint; profiling via memCallWrites), so RET does not meet FormAvoidsOkPL
  (route: `ExcCallOk.callOk_gcsPop`, IsaWitness main 90dc4cc3f, gives `ws = []` under PartTakenQ
  at an ExcCtx call site; not yet wired),
  (e) `userP` at the first cycle (part of `h0`).
* `hProg`: DISCHARGED in `card_quiet` by `Progress.progress` (surge's D2f) with
  `Q := QuietPend`; `hq0`/`hkeep` (QuietPend at entry, kept by user cycles) stay OPEN as
  environment facts. Formerly: progress at each body PC under the oracle `Q` (D2, surge; the first `CardProgress`
  QuietReq/ProgressAt is SUPERSEDED (D1746, vacuous): `Q` stays generic here until the
  pending-state replacement lands); `hq0`, `hkeep`: `Q` at entry and kept by user cycles
  (`QuietKept`: an environment fact, no pending interrupt across the run; the join takes the
  other branch as a kernel AsyncEvent).
* `hout`: the return address is outside the body (RetOutside).
* Release context: hCL, hS4, hP, hClean, hDraws and the Facts instances (`hpure` is discharged
  by `DrawsPure.pure_AccessDescriptor`, reviewer-2 LOW-1).
* Carries before the first claim (burn-3, cd62cc1 review):
  1. Universal conclusion (DONE, `card_safe`): `card` gives SOME returning run with X0 = flow;
     `card_safe` gives EVERY run: any `RunIn (UserCycle real inv) (InLine base 35) n s t` (each
     state before `t` in the body) with `t.PC = X30` has X0 = flow. It needs only h0, hRebuild
     and hout (safety; no Q/hkeep/hProg); burn-3 PASS (RunIn = first return, X30 outside the
     body). `card_noEscape`: every such run ends in the body or at X30 with X0 = flow.
  2. Joint satisfiability of h0/hRebuild/hkeep/hProg (owners: S3Rebuild l6-prove, D2 surge, this
     card): show the OPEN hypotheses are not refuted by the model (no user cycle from Inv k breaks
     Ready (k+1) via an SEE reset or an async entry), at least a one-cycle witness at k = 0 with
     h0 and the first ALU step's hRebuild discharged. Until then the card may be vacuous.
-/
open IsaWitness.Release.Export.SvebM1b (kit_hend_of ret_gpr_K)
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- The last step, `ret`. -/
private theorem last (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 34 s) (hcyc : UserCycle real inv s t) : Final a0 a1 a2 a3 b0 b1 b2 b3 g0 t := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, ⟨hreach, hlow⟩, -⟩ := hI0
  have hend := kit_hend_of (w := words 34) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hg, _⟩ := ret_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc _ hf (by decide +kernel)
    ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hend
  have hsg : (seeReset s).regs.gpr = s.regs.gpr := rfl
  have h30 : s.regs.gpr[30] = (run a0 a1 a2 a3 b0 b1 b2 b3 g0 34).x30 := congrArg Rs.x30 htr
  have h0 : s.regs.gpr[0] = (run a0 a1 a2 a3 b0 b1 b2 b3 g0 34).x0 := congrArg Rs.x0 htr
  have hr := result a0 a1 a2 a3 b0 b1 b2 b3 g0
  have e : run a0 a1 a2 a3 b0 b1 b2 b3 g0 35 = run a0 a1 a2 a3 b0 b1 b2 b3 g0 34 :=
    (run.eq_2 a0 a1 a2 a3 b0 b1 b2 b3 g0 34).trans (step34 a0 a1 a2 a3 b0 b1 b2 b3 _)
  rw [e] at hr
  refine ⟨?_, ?_⟩
  · rw [hpc, hsg, h30, run_x30]
  · rw [hg, hsg, h0, hr]

/-- Every body step: PC + 4 and the tracked registers advance. -/
theorem bodyAll (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) : ∀ (k : Nat), k + 1 < 35 → ∀ (s t : State),
    Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → UserCycle real inv s t →
    t.regs._PC = s.regs._PC + 4#64 ∧ track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 (k + 1)
  | 0, _ => body0 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 1, _ => body1 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 2, _ => body2 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 3, _ => body3 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 4, _ => body4 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 5, _ => body5 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 6, _ => body6 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 7, _ => body7 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 8, _ => body8 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 9, _ => body9 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 10, _ => body10 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 11, _ => body11 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 12, _ => body12 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 13, _ => body13 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 14, _ => body14 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 15, _ => body15 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 16, _ => body16 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 17, _ => body17 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 18, _ => body18 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 19, _ => body19 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 20, _ => body20 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 21, _ => body21 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 22, _ => body22 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 23, _ => body23 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 24, _ => body24 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 25, _ => body25 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 26, _ => body26 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 27, _ => body27 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 28, _ => body28 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 29, _ => body29 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 30, _ => body30 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 31, _ => body31 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 32, _ => body32 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | 33, _ => body33 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0
  | n + 34, h => absurd h (by omega)

/-- **lessThanBit, entry to return.** From the entry (PC = `base`, the entry bundle `h0`), under
the step-rebuild `hRebuild` and progress `hProg` (named OPEN hypotheses), a run of user cycles
reaches X30 with X0 = `flow` of the two objects' limbs. -/
theorem card (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (s : State) (hpc : s.regs._PC = base)
    (hout : ¬ InLine base 35 s.regs.gpr[30])
    (h0 : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s))
    (hRebuild : ∀ (k : Nat) (s' t' : State), k + 1 < 35 → Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s' →
      UserCycle real inv s' t' → Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t'))
    (Q : State → Prop) (hq0 : Q s) (hkeep : OracleKeptG (UserCycle real inv) Q)
    (hProg : StepProgG (UserCycle real inv)
      (LineI base 35 s.regs.gpr[30] (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr))
        (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr))) (InLine base 35) Q) :
    ∃ (m : Nat) (t : State), RunG (UserCycle real inv) m s t ∧ t.regs._PC = s.regs.gpr[30] ∧
      t.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 := by
  obtain ⟨m, t, hrun, hret, hfin, _⟩ := line_entryToReturn (UserCycle real inv) base
    s.regs.gpr[30] 35 (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) Q
    (by decide) (by decide) hout
    (fun k s' t' hk hpc' hI' hc => by
      obtain ⟨hp, htr⟩ := bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 _ k hk s' t' hI' hc
      exact ⟨by rw [hp]; exact pc_next base _ k hpc', htr, hRebuild k s' t' hk hI' hc⟩)
    (fun s' t' _ hI' hc => by
      have hf := last I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 _ s' t' hI' hc
      exact ⟨hf.1, hf⟩)
    hProg hkeep s hpc ⟨rfl, h0⟩ hq0
  exact ⟨m, t, hrun, hret, hfin.2⟩

open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend) in
/-- **The card with progress discharged** (surge's D2f, `Progress.progress`): the oracle is
`QuietPend` (no pending interrupt), kept by user cycles (`hkeep`, an environment fact) and holding
at entry (`hq0`). -/
theorem card_quiet (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (s : State)
    (hpc : s.regs._PC = base) (hout : ¬ InLine base 35 s.regs.gpr[30])
    (h0 : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s))
    (hRebuild : ∀ (k : Nat) (s' t' : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s' →
      UserCycle real inv s' t' →
      Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t'))
    (hq0 : QuietPend s.regs)
    (hkeep : OracleKeptG (UserCycle real inv) (fun s => QuietPend s.regs)) :
    ∃ (m : Nat) (t : State), RunG (UserCycle real inv) m s t ∧ t.regs._PC = s.regs.gpr[30] ∧
      t.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 :=
  card I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base s hpc hout h0
    hRebuild (fun s => QuietPend s.regs) hq0 hkeep
    (Progress.progress I hI inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) base s.regs.gpr[30]
      (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) hS4 hout)

/-- **`h34` from an entry bound**: X30 at the RET start is the entry `g0.x30` (no body word
writes it), so a user-VA return address (`g0.x30 < 2^55`) gives the RET site's bound. -/
theorem x30_bound (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (hx : g0.x30.toNat < 2 ^ 55) :
    ∀ s t : State, Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 33 s →
      UserCycle real inv s t → ((seeReset t).regs.gpr[30]).toNat < 2 ^ 55 := by
  intro s t hI' hc
  have htr := (bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 33
    (by decide) s t hI' hc).2
  have e := congrArg Rs.x30 htr
  rw [run_x30] at e
  have e' : (seeReset t).regs.gpr[30] = g0.x30 := e
  rw [e']; exact hx

/-- **Step safety with an extra kept predicate** `X` (for the join's code/data image,
l6-prove H2): `card_stepSafe` over `Inv k s ∧ X s`, with `X` carried by `hRebuildX` (which may use
the line's PC fact). -/
theorem card_stepSafeX (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64)
    (g0 : Rs) (hout : ¬ InLine base 35 g0.x30)
    (hRebuildX : ∀ (k : Nat) (s' t' : State), k + 1 < 35 →
      s'.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s' → X s' →
      UserCycle real inv s' t' →
      Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t') ∧ X t') :
    StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30 :=
  stepSafe_line (UserCycle real inv) base g0.x30 35
    (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s)
    (Final a0 a1 a2 a3 b0 b1 b2 b3 g0) (by decide) (by decide) hout
    (fun k s' t' hk hpc' hI' hc => by
      obtain ⟨hp, htr⟩ := bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3
        _ k hk s' t' hI'.1 hc
      obtain ⟨hr, hx⟩ := hRebuildX k s' t' hk hpc' hI'.1 hI'.2 hc
      exact ⟨by rw [hp]; exact pc_next base _ k hpc', ⟨htr, hr⟩, hx⟩)
    (fun s' t' _ hI' hc =>
      have hf := last I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 _ s' t' hI'.1 hc
      ⟨hf.1, hf⟩)

/-- **Step safety of the body** (for the join, l6-prove J5'): from body index `k` every user cycle
stays on the line (`Inv (k+1)` at the next PC) or ends in `Final` at the return address `g0.x30`. -/
theorem card_stepSafe (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hout : ¬ InLine base 35 g0.x30)
    (hRebuild : ∀ (k : Nat) (s' t' : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s' →
      UserCycle real inv s' t' →
      Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t')) :
    StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30 (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30 :=
  stepSafe_line (UserCycle real inv) base g0.x30 35
    (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0)
    (Final a0 a1 a2 a3 b0 b1 b2 b3 g0) (by decide) (by decide) hout
    (fun k s' t' hk hpc' hI' hc => by
      obtain ⟨hp, htr⟩ := bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3
        _ k hk s' t' hI' hc
      exact ⟨by rw [hp]; exact pc_next base _ k hpc', htr, hRebuild k s' t' hk hI' hc⟩)
    (fun s' t' _ hI' hc =>
      have hf := last I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 _ s' t' hI' hc
      ⟨hf.1, hf⟩)

/-- **Every run** (burn-3 carry 1): any run from the entry that stays in the body until it
reaches the return address returns X0 = `flow` of the limbs. Safety only: no progress oracle. -/
theorem card_safe (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (s : State)
    (hpc : s.regs._PC = base) (hout : ¬ InLine base 35 s.regs.gpr[30])
    (h0 : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s))
    (hRebuild : ∀ (k : Nat) (s' t' : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s' →
      UserCycle real inv s' t' → Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1)
        (seeReset t')) :
    ∀ (n : Nat) (t : State), RunIn (UserCycle real inv) (InLine base 35) n s t →
      t.regs._PC = s.regs.gpr[30] → t.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3 := by
  intro n t hrun hret
  have hs := stepSafe_line (UserCycle real inv) base s.regs.gpr[30] 35
    (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr))
    (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) (by decide) (by decide) hout
    (fun k s' t' hk hpc' hI' hc => by
      obtain ⟨hp, htr⟩ := bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3
        _ k hk s' t' hI' hc
      exact ⟨by rw [hp]; exact pc_next base _ k hpc', htr, hRebuild k s' t' hk hI' hc⟩)
    (fun s' t' _ hI' hc =>
      have hf := last I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 _ s' t' hI' hc
      ⟨hf.1, hf⟩)
  have hIt := runIn_inv _ _ _ _ _ hs hrun (Or.inl ⟨0, by decide, by simp [hpc], rfl, h0⟩)
  rcases hIt with ⟨k, hk, hpk, _⟩ | ⟨_, hf⟩
  · exact absurd ⟨k, hk, hret ▸ hpk⟩ hout
  · exact hf.2

/-- **No escape** (burn-3 LOW): every run from the entry that stays in the body before its last
state ends in the body or at X30 with X0 = `flow` (the "not returned, or returned with the result"
half of a safety contract). -/
theorem card_noEscape (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (s : State)
    (hpc : s.regs._PC = base) (hout : ¬ InLine base 35 s.regs.gpr[30])
    (h0 : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s))
    (hRebuild : ∀ (k : Nat) (s' t' : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s' →
      UserCycle real inv s' t' → Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1)
        (seeReset t')) :
    ∀ (n : Nat) (t : State), RunIn (UserCycle real inv) (InLine base 35) n s t →
      InLine base 35 t.regs._PC ∨
        (t.regs._PC = s.regs.gpr[30] ∧ t.regs.gpr[0] = flow a0 a1 a2 a3 b0 b1 b2 b3) := by
  intro n t hrun
  by_cases hin : InLine base 35 t.regs._PC
  · exact Or.inl hin
  · right
    have hs := stepSafe_line (UserCycle real inv) base s.regs.gpr[30] 35
      (Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr))
      (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) (by decide) (by decide) hout
      (fun k s' t' hk hpc' hI' hc => by
        obtain ⟨hp, htr⟩ := bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2
          b3 _ k hk s' t' hI' hc
        exact ⟨by rw [hp]; exact pc_next base _ k hpc', htr, hRebuild k s' t' hk hI' hc⟩)
      (fun s' t' _ hI' hc =>
        have hf := last I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 _ s' t' hI'
          hc
        ⟨hf.1, hf⟩)
    have hIt := runIn_inv _ _ _ _ _ hs hrun (Or.inl ⟨0, by decide, by simp [hpc], rfl, h0⟩)
    rcases hIt with ⟨k, hk, hpk, _⟩ | ⟨hr, hf⟩
    · exact absurd ⟨k, hk, hpk⟩ hin
    · exact ⟨hr, hf.2⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
