/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
public import CertiFFI.Card.Entry.CallSafety.WorksEnd
public import CertiFFI.Card.Entry.SignRetry

/-! Calling a certified function (`Works` or `WorksSigned`) while carrying `Pac.SameKey`
across the call, plus:
- `code_below_topBit`: every code address in `E` has no bits set from `Pac.topBit s`
  upward, discharging the callee's return-address condition automatically.
- `comesBackSigned` / `comesBackSignedSome`: generalizes `Claim.comesBack` so callees may
  contain `PACIASP` and `AUTIASP` (which always advance PC by 4 when not trapping).
No premise assumes that the callee preserves the signing key: instead the callee's claim is
instantiated at `Claim.planOf (f :: reaches)`, whose instructions are checked by `allKeysOk`,
and the access record is carried back to the caller's plan. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SignedCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.Walk (Ready BranchOk)
open IsaWitness.Release.Export.Walk.Pac (btc_self link_run no_bti pad_run see_get see_twice)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open Sail ArmFull ArmFull.Functions
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open CertiFFI.Card.Entry.CallSafety.Claim (Code Loaded only)
open CertiFFI.Card.Entry.CallSafety.PathCall (Entry Supplied Left WorksAt calleeAreas)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-! ## Every code address in `E` lies below `2 ^ Pac.topBit s` -/

/-- Every code address in `E` has no bits set from `Pac.topBit s` upward.
Bits from 55 upward are false by `E.Safe.low`; bits in `[Pac.topBit s, 55)` are false
because `Cursor.image` gives a succeeding `el0FetchPA?` at `p`, which requires
`vaOutOfRange = false` for the low-half translation config (`cfgAt_sameHalf`). -/
theorem code_below_topBit {E : Env} {pc p : BitVec 64} {w : BitVec 32} {s : State}
    (hAt : At E pc s) (good : E.Safe) (hcode : E.code p w) :
    ∀ i, Pac.topBit s ≤ i → p.getLsbD i = false := by
  have hlow : p.toNat + 4 ≤ 2 ^ 55 := good.low p w hcode
  have hbit_high : ∀ k, 55 ≤ k → p.getLsbD k = false := by
    intro k hk
    have hlt : p.toNat < 2 ^ k :=
      Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hk)
    change p.toNat.testBit k = false
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  have hbit55 : p.getLsbD 55 = false := hbit_high 55 (Nat.le_refl 55)
  intro i hi
  by_cases h55 : 55 ≤ i
  · exact hbit_high i h55
  · obtain ⟨_, w₀, _, cur⟩ := hAt
    obtain ⟨img, himg, _⟩ := (cur.image p w hcode).image
    have hfetch := (himg 0 (by decide)).2.1
    rw [BitVec.add_zero] at hfetch
    unfold Translate.el0FetchPA? at hfetch
    cases hcfg : Translate.cfgAt (seeReset s) p with
    | none => simp [hcfg] at hfetch
    | some c =>
      rw [hcfg] at hfetch
      have hcfg0 : Translate.cfgAt (seeReset s) 0#64 = some c :=
        (SvebViewKeep.cfgAt_sameHalf (seeReset s) 0#64 p (by rw [hbit55]; decide)).trans hcfg
      have htop : Pac.topBit s = c.iaBits := by
        unfold Pac.topBit Translate.Cfg.iaBits
        rw [hcfg0]
      rw [htop] at hi
      let acc : Translate.Access := { fetch := true, read := false, write := false, aligned := true }
      have hoor : c.vaOutOfRange acc p = false := by
        cases hv : c.vaOutOfRange acc p with
        | false => rfl
        | true =>
          exfalso
          have htr : Translate.translate c (Translate.memOf (seeReset s)) acc p =
              { reads := [], leaf := none,
                alts := [{ outcome := .fault .translation 0, update := none }],
                residuals := [] } := by
            unfold Translate.translate
            simp [hv]
          change (Option.bind
            (Translate.okResult (Translate.translate c (Translate.memOf (seeReset s)) acc p))
            (fun x => some x.1)).isSome = true at hfetch
          rw [htr] at hfetch
          simp [Translate.okResult] at hfetch
      unfold Translate.Cfg.vaOutOfRange at hoor
      have haddrTop : 55 ≤ c.addrTop acc := by
        unfold Translate.Cfg.addrTop
        split
        · decide
        · split <;> decide
      have hnotlt : ¬ (c.addrTop acc < c.iaBits) := by omega
      have hupper : Translate.upperHalf p = false := hbit55
      simp only [hnotlt, ↓reduceIte, hupper, Bool.false_eq_true, bne_eq_false_iff_eq] at hoor
      unfold Translate.field at hoor
      have hk : i - c.iaBits < c.addrTop acc + 1 - c.iaBits := by omega
      have htest := congrArg (fun n => Nat.testBit n (i - c.iaBits)) hoor
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at htest
      simp only [Nat.zero_testBit, decide_eq_true hk, Bool.true_and] at htest
      have heq : c.iaBits + (i - c.iaBits) = i := by omega
      rw [heq] at htest
      exact htest

/-! ## `PACIASP` and `AUTIASP` always advance PC by 4 in any user cycle -/

section PacPc
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardProgress IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildMem IsaWitness.Release.Export.SvebM1b
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
local notation "Prepare" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.prepareSP
local notation "SignProg" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.executeProg
  IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "CheckProg" => IsaWitness.Forms.Impl.Forms.System.PacHint.program true
  IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "Pad" => IsaWitness.Forms.Impl.EodCases.eodW
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix

private def PcOrUp (q : Regs) (P : Prog) (z : State) : Prop :=
  (∃ u, P.run z = .ok () u ∧ u.regs._PC = q._PC ∧
    Register.__BranchTaken.get u.regs = Register.__BranchTaken.get q) ∨
  ∃ u, P.run z = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2

private theorem call_pc {z : State} {op : PacOp} {q : Regs}
    (hpc : z.regs._PC = q._PC)
    (hbt : Register.__BranchTaken.get z.regs = Register.__BranchTaken.get q)
    (h : Pac.EndsOrUp z op.run z) :
    PcOrUp q (Prog.call (fun _ => Call.pac op) fun w =>
      .setRegs (fun _ => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 w)
        [.gpr ⟨30, by decide⟩] .done) z := by
  rcases h with ⟨v, h⟩ | ⟨u, go, up⟩
  · obtain ⟨u, a, go, -, e⟩ := link_run h
    refine .inl ⟨u, go, ?_, ?_⟩
    · rw [e]; exact hpc
    · rw [e]; exact hbt
  · refine .inr ⟨u, ?_, up⟩
    have r' : (Call.pac op).run z = .error (.User (.Error_ExceptionTaken ())) u := go
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, r']

private theorem check_word_pc {s : State} {pc : BitVec 64} (r : Ready s pc Pac.checkWord)
    (bt : BranchOk s) (K : Pac.Signing (seeReset s).regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32}
    (hre : ReachExec (seeReset s) sF sX drawn Pac.checkWord)
    (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields)
    (hcl : classify fullInventory Pac.checkWord = some d) (hcs : cs ∈ d.witness.spec.cases) :
    PcOrUp sX.regs (cs.prog Rat d.fields) sX := by
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _
    IsaWitness.Forms.Impl.Forms.System.Autia.data rfl
    Pac.checkWord (by decide +kernel) ⟨1#1, 1#1⟩ (by decide +kernel)
    (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.System.Autia.form.seeIndex [] (Pad b CheckProg))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  let k := IsaWitness.Forms.Impl.Forms.System.Autia.form.seeIndex
  let z : State := { sX with regs := Register.SEE.set k sX.regs }
  have hz : z.regs = Register.BTypeCompatible.set (Register.BTypeCompatible.get z.regs)
      (Register.SEE.set k sX.regs) := (btc_self _).symm
  obtain ⟨c, -, S, -, -, -, -⟩ := Pac.reached r K hre k _ hz
  have e : (Lead k [] (Pad b CheckProg)).run sX = (CheckProg).run z :=
    (show _ = (Pad b CheckProg).run z from rfl).trans
      (pad_run fun _ => no_bti r bt hre k _ hz)
  unfold PcOrUp
  show (∃ u, (Lead k [] (Pad b CheckProg)).run sX = _ ∧ _) ∨
    ∃ u, (Lead k [] (Pad b CheckProg)).run sX = _ ∧ _
  rw [e, Pac.check_eq S.pauth]
  exact call_pc rfl rfl (Pac.call_any r K hre k _ hz rfl rfl _ _).2

private theorem pac_word_pc {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (bt : BranchOk s) (K : Pac.Signing (seeReset s).regs)
    (hw : Pac.signWord = w ∨ Pac.checkWord = w) {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32}
    (hre : ReachExec (seeReset s) sF sX drawn w) {d : DecodedForm fullInventory}
    {cs : Case d.witness.spec.Fields} (hform : ExecForm Rat fullInventory w sX sExec d cs) :
    (∃ u, (cs.prog Rat d.fields).run sExec = .ok () u ∧ u.regs._PC = sX.regs._PC ∧
      Register.__BranchTaken.get u.regs = Register.__BranchTaken.get sX.regs) ∨
    (∃ u, (cs.prog Rat d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ 0#2) ∨
    ∃ n u, (cs.prog Rat d.fields).run sExec = .error (.User (.Error_See n)) u := by
  have back : ∀ {P : Prog} {z : State}, PcOrUp sX.regs P z →
      (∃ u, P.run z = .ok () u ∧ u.regs._PC = sX.regs._PC ∧
        Register.__BranchTaken.get u.regs = Register.__BranchTaken.get sX.regs) ∨
      (∃ u, P.run z = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2) ∨
      ∃ n u, P.run z = .error (.User (.Error_See n)) u :=
    fun h => h.elim .inl fun h => .inr (.inl h)
  rcases hw with rfl | rfl
  · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -, habove, -⟩⟩ := hform
    · obtain ⟨n, z, er, -⟩ := Pac.first_pass d hcl cs hcs sExec
      exact .inr (.inr ⟨n, z, er⟩)
    obtain ⟨n, z0, er, hz0, hm0, ht0⟩ := Pac.first_pass d0 hcl0 c0 hc0 sX
    rw [er] at hrun0; cases hrun0
    rw [hz0, see_get] at habove
    have hshape := Pac.above_transfer IsaWitness.Forms.Impl.Forms.System.PaciaHint.form
      IsaWitness.Forms.Impl.Forms.System.PaciaHint.data rfl
      Pac.signWord (by decide +kernel) ⟨1#1, 1#1⟩ (by decide +kernel)
      (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.System.PaciaHint.form.seeIndex []
        (if b then Prepare (Pad true SignProg) else SignProg))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, rfl⟩
          · cases hc2)
      d habove cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    let k := IsaWitness.Forms.Impl.Forms.System.PaciaHint.form.seeIndex
    let z : State := { sExec with regs := Register.SEE.set k sExec.regs }
    have zr : z.regs = Register.SEE.set k sX.regs := by
      show Register.SEE.set k sExec.regs = _
      rw [hz0, see_twice]
    have finish : ∀ (y : State) (b' : Bool), y.regs = Register.BTypeCompatible.set b' z.regs →
        y.mem = sX.mem → y.tags = sX.tags → PcOrUp sX.regs (SignProg) y := by
      intro y b' hy hm ht
      rw [zr] at hy
      obtain ⟨c, -, S, -, -, -, -⟩ := Pac.reached r K hre k b' hy
      unfold PcOrUp
      rw [Pac.sign_eq S.pauth]
      exact call_pc (by rw [hy]; rfl) (by rw [hy]; rfl) (Pac.call_any r K hre k b' hy hm ht _ _).1
    refine back ?_
    cases b
    · exact finish z (Register.BTypeCompatible.get z.regs) (btc_self _).symm hm0 ht0
    · obtain ⟨y, b', go, hy, hm, -, ht⟩ := Pac.prepare_run (Pad true SignProg) z
      have F := finish y b' hy (hm.trans hm0) (ht.trans ht0)
      have e : (Lead k [] (Prepare (Pad true SignProg))).run sExec = (SignProg).run y :=
        (show _ = (Prepare (Pad true SignProg)).run z from rfl).trans
          (go.trans (pad_run fun _ => no_bti r bt hre k b' (zr ▸ hy)))
      unfold PcOrUp at F ⊢
      show (∃ u, (Lead k [] (Prepare (Pad true SignProg))).run sExec = _ ∧ _) ∨
        ∃ u, (Lead k [] (Prepare (Pad true SignProg))).run sExec = _ ∧ _
      rw [e]; exact F
  · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, hsee, -⟩⟩ := hform
    · exact back (check_word_pc r bt K hre d cs hcl hcs)
    · exfalso
      rcases Pac.check_word r bt K hre d0 c0 hcl0 hc0 with ⟨u, er, -⟩ | ⟨u, er, -⟩
      · rw [er] at hrun0; cases hrun0
      · rw [er] at hrun0; cases hrun0; cases hsee

/-- In any user cycle of `PACIASP` or `AUTIASP` (for arbitrary `x30`), the next PC is `pc + 4`. -/
theorem pac_cycle_pc {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (bt : BranchOk s) (K : Pac.Signing (seeReset s).regs)
    (hw : Pac.signWord = w ∨ Pac.checkWord = w) (cyc : UserCycle Rat fullInventory s t) :
    t.regs._PC = pc + 4#64 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, f, B⟩ := r.start
  have hfw := hfw_of_fetch B.hfetch
  obtain ⟨_, houtC, hnexc, _⟩ := cyc
  cases houtC with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw' : w' = w := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hre⟩ := hexec
    rcases pac_word_pc r bt K hw hre hform with ⟨u, go, hpcMid, hbtMid⟩ | ⟨u, go, up⟩ | ⟨n, u, go⟩
    · have go' : (cs.prog Rat d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [go] at h; cases h
      rw [go] at go'; cases go'
      obtain ⟨hpcX, hbtX⟩ := IsaWitness.Std.SveV1.reachedPc (reachFetchHyp B.H) hre
      have hbtX' : Register.__BranchTaken.get sX.regs = false := hbtX
      rw [hendp.pcAdvance, hbtMid, hbtX']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpcMid, hpcX]
      exact congrArg (· + 4#64) r.atPC
    · exfalso
      rcases hmid with h | ⟨h, el⟩ <;> rw [go] at h <;> cases h
      exact up el
    · exfalso
      rcases hmid with h | ⟨h, el⟩ <;> rw [go] at h <;> cases h

end PacPc

/-! ## `comesBack` for callees that may contain `PACIASP` and `AUTIASP` -/

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Hint instructions that always step to `pc + 4`: `NOP`, `BTI` (all 4 forms), `PACIASP`, `AUTIASP`. -/
def isHintStep (w : BitVec 32) : Bool :=
  w == Listing.Op.nop.encode ||
  w == 0xD503241F#32 || w == 0xD503245F#32 || w == 0xD503249F#32 || w == 0xD50324DF#32 ||
  w == Listing.Op.paciasp.encode || w == Listing.Op.autiasp.encode

/-- Like `Claim.Code.returnsTo`, but also permits `BTI`, `PACIASP`, and `AUTIASP` (when they do not lie
at `next - 4`, since they always advance PC by 4). -/
def returnsToSigned (f : Code) (next : BitVec 64) : Bool :=
  (List.range f.text.count).all fun i =>
    let pc := Layout.pc f.pc f.text i
    let w := f.text.words i
    pc != next &&
      if isHintStep w then
        pc + 4#64 != next
      else
        wordContinuesOk w || w == retX30Word

theorem returnsToSigned_at {f : Code} {next : BitVec 64} (h : returnsToSigned f next = true)
    {i : Nat} (hi : i < f.text.count) :
    Layout.pc f.pc f.text i ≠ next ∧
    (isHintStep (f.text.words i) = true → Layout.pc f.pc f.text i + 4#64 ≠ next) ∧
    (isHintStep (f.text.words i) = false →
      wordContinuesOk (f.text.words i) = true ∨ f.text.words i = retX30Word) := by
  have r := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨miss, rest⟩ := Bool.and_eq_true_iff.mp r
  refine ⟨bne_iff_ne.mp miss, fun e => ?_, fun e => ?_⟩
  · rw [ite_eq_left e] at rest
    exact bne_iff_ne.mp rest
  · have ne : ¬ isHintStep (f.text.words i) = true := by rw [e]; decide
    rw [ite_eq_right ne] at rest
    exact (Bool.or_eq_true_iff.mp rest).imp id beq_iff_eq.mp

theorem only_safe_signed {E : Env} {fs : List Code} {next : BitVec 64}
    (good : E.Safe) (back : ∀ c ∈ fs, returnsToSigned c next = true) : (only E fs next).Safe := by
  refine ⟨fun p w h => good.region p w h.1, ?_, fun p w h => good.low p w h.1, fun p w h => good.clear p w h.1⟩
  rintro p w ⟨_, c, hc, i, hi, rfl⟩
  exact (returnsToSigned_at (back c hc) hi).1

private theorem lastStepSigning {E : Env} {main : Nat} {k l : LinuxK} {b z : State} {xs ks os}
    (path : PathOf (cycleEdge main) k b xs ks os l z)
    (each : ∀ st ∈ xs, Within E st ∧ ∃ w, E.code st.pre.regs._PC w ∧ Pac.KeyOk w)
    (K : Pac.Signing (seeReset b).regs) (ne : xs ≠ []) :
    ∃ p ∈ xs, p.post = z ∧ SailCycleV42 Rat p.pre p.post ∧ p.post.regs.PSTATE.EL = 0#2 ∧
      Pac.Signing (seeReset p.pre).regs := by
  induction path with
  | nil => exact absurd rfl ne
  | cons pre edge tail ih =>
    subst pre
    cases tail with
    | nil =>
      exact ⟨_, List.mem_cons_self .., rfl, edge.2.2.2.2.2.1, edge.2.2.2.2.2.2.2, K⟩
    | cons pre' edge' tail' =>
      have A := Pac.path_keeps (.cons rfl edge (.nil _ _))
        (fun x hx => by cases List.mem_singleton.mp hx; exact each _ (List.mem_cons_self ..)) K
      obtain ⟨p, mp, rest⟩ := ih
        (fun st hst => each st (List.mem_cons_of_mem _ hst)) (Pac.signing_keeps A K) (by simp)
      exact ⟨p, List.mem_cons_of_mem _ mp, rest⟩

/-- Like `Claim.comesBack`, but allowing `PACIASP` and `AUTIASP` inside the callee (`returnsToSigned`),
using that every row of `plan` satisfies `Pac.KeyOk` and `Pac.Signing` holds at the callee entry. -/
theorem comesBackSigned {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {n : Nat}
    {next : BitVec 64} {w : BitVec 32} {f : Code} {reaches : List Code} {v : State}
    {Post : State → Prop}
    (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (back : ∀ c ∈ f :: reaches, returnsToSigned c next = true)
    (keyRows : ∀ q op d, plan q = some (op, d) → Pac.KeyOk op.encode)
    (signV : Pac.Signing (seeReset v).regs) (resume : E.code next w)
    (start : At E (Layout.pc f.pc f.text 0) v) (link : v.regs.gpr[30] = next)
    (claim : Claim.Returns plan (only E (f :: reaches) next) v scope n Post) :
    Claim.ComesBack plan E scope n next v Post := by
  have low : next.toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨t, ran, log, stop, post⟩ := claim low link
  obtain ⟨_, _, _, first⟩ := start
  have up := fun main k xs ks os (path : PathOf (cycleEdge main) k v xs ks os k t) =>
    Claim.lift (plan := plan) (scope := scope) (fs := f :: reaches) (next := next) good first.image path
  have paths : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs,
      Within E p ∧ Walks (seeReset v) (seeReset p.pre) ∧ ∃ op m, plan p.pre.regs._PC = some (op, m) ∧ Retired E scope p op m := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := log.visits main k
    exact ⟨xs, ks, os, path, len, fun p m => (up main k xs ks os path each p m).1⟩
  have bare : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k v xs ks os k t ∧ xs.length = n ∧ ∀ p ∈ xs, Within E p := by
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := paths main k
    exact ⟨xs, ks, os, path, len, fun p m => (each p m).1⟩
  refine ⟨t, ⟨bare, ran.walk, ran.agree, ran.extra, ran.vec, ran.frame⟩, ?_, post,
    ⟨⟨bare, log.run.walk, log.run.agree, log.run.extra, log.run.vec, log.run.frame⟩, paths⟩⟩
  obtain ⟨k⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 k
  have ne : xs ≠ [] := by
    rintro rfl
    cases path
    exact (returnsToSigned_at (back f (List.mem_cons_self ..)) live).1 (first.ready.atPC.symm.trans stop)
  have eachKey : ∀ st ∈ xs, Within (only E (f :: reaches) next) st ∧
      ∃ w', (only E (f :: reaches) next).code st.pre.regs._PC w' ∧ Pac.KeyOk w' := by
    intro st hst
    obtain ⟨win, _, op, d, row, ret⟩ := each st hst
    exact ⟨win, op.encode, ret.code, keyRows _ op d row⟩
  obtain ⟨p, m, last, cycle, el, signP⟩ := lastStepSigning path eachKey signV ne
  obtain ⟨⟨⟨_, _, own, _⟩, _, op, _, _, r⟩, clear, c, hc, i, hi, here⟩ := up 0 k xs ks os path each p m
  have test := returnsToSigned_at (back c hc) hi
  have same : c.text.words i = op.encode :=
    det _ _ _ ((Claim.loaded_mem _ loaded c hc).code i hi) (here ▸ r.code)
  subst last
  have notPac : op.encode ≠ Listing.Op.paciasp.encode ∧ op.encode ≠ Listing.Op.autiasp.encode := by
    have elimPac : ∀ (hw : Pac.signWord = op.encode ∨ Pac.checkWord = op.encode), False := by
      intro hw
      have cyc : UserCycle Rat fullInventory p.pre p.post :=
        Pac.cycle_of_run r.cursor.ready (fun sF sX drawn d cs e s1 hre cl hc er see => by
          rcases hw with h | h
          · rw [← h] at cl ⊢
            obtain ⟨_, z, er', hz, -⟩ := Pac.first_pass d cl cs hc sX
            rw [er'] at er; cases er
            rw [hz, see_get]; exact Pac.second_pass
          · have hready : Ready p.pre p.pre.regs._PC Pac.checkWord := h ▸ r.cursor.ready
            rw [← h] at hre cl
            exfalso
            rcases Pac.check_word hready r.cursor.bt signP hre d cs cl hc with ⟨_, er', -⟩ | ⟨_, er', -⟩
            · rw [er'] at er; cases er
            · rw [er'] at er; cases er; cases see) cycle el
      have hpc := pac_cycle_pc r.cursor.ready r.cursor.bt signP hw cyc
      have hnext : Layout.pc c.pc c.text i + 4#64 = next := by
        rw [← here, ← hpc]; exact stop
      rcases hw with h | h <;> exact test.2.1 (by rw [same, ← h]; decide +kernel) hnext
    exact ⟨fun e => elimPac (.inl ((by decide +kernel : Pac.signWord = Listing.Op.paciasp.encode).trans e.symm)),
           fun e => elimPac (.inr ((by decide +kernel : Pac.checkWord = Listing.Op.autiasp.encode).trans e.symm))⟩
  have notBti : ¬ Pac.BtiWord op.encode := by
    intro hbti
    obtain ⟨u, post, -⟩ := Pac.btiStep r.cursor.ready r.cursor.bt r.cursor.sep hbti
    have eqU : u = p.post := by
      have x : SailCycleV42 Rat p.pre u := post.cycle.1
      unfold SailCycleV42 at x cycle
      injection x.symm.trans cycle
    have hnext : Layout.pc c.pc c.text i + 4#64 = next := by
      rw [← here, ← r.cursor.ready.atPC, ← post.pc, eqU]; exact stop
    have hhint : isHintStep (c.text.words i) = true := by
      rw [same]
      rcases hbti with h | h | h | h <;> simp [isHintStep, h]
    exact test.2.1 hhint hnext
  refine Claim.land good r.cursor r.nr (fun h => ?_) (fun h => ?_) (by have := good.low _ _ r.code; omega)
    cycle el clear own stop resume
  · rw [here]
    exact test.2.1 (by rw [same, h]; decide +kernel)
  · rw [← same]
    refine test.2.2 ?_
    have neNop : op.encode ≠ Listing.Op.nop.encode := fun e => by
      have plain : ¬ op.single = true := by
        intro s
        unfold Listing.Op.single at s
        split at s
        · exact h rfl
        · exact notPac.1 rfl
        · exact notPac.2 rfl
        · cases s
      have raise := r.nr.ordinary plain
      rw [e] at raise
      exact absurd raise (by decide +kernel)
    rw [same]
    simp only [isHintStep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨neNop, fun e => notBti (.inl e)⟩, fun e => notBti (.inr (.inl e))⟩,
      fun e => notBti (.inr (.inr (.inl e)))⟩, fun e => notBti (.inr (.inr (.inr e)))⟩, notPac.1⟩, notPac.2⟩

/-- Like `Claim.comesBackSome`, allowing `PACIASP` and `AUTIASP` inside the callee. -/
theorem comesBackSignedSome {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {next : BitVec 64} {w : BitVec 32} {f : Code} {reaches : List Code} {v : State}
    {Post : State → Prop}
    (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (back : ∀ c ∈ f :: reaches, returnsToSigned c next = true)
    (keyRows : ∀ q op d, plan q = some (op, d) → Pac.KeyOk op.encode)
    (signV : Pac.Signing (seeReset v).regs) (resume : E.code next w)
    (start : At E (Layout.pc f.pc f.text 0) v) (link : v.regs.gpr[30] = next)
    (claim : Claim.Stops plan (only E (f :: reaches) next) v scope Post) :
    ∃ n, Claim.ComesBack plan E scope n next v Post := by
  have low : next.toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨n, t, h⟩ := claim low link
  exact ⟨n, comesBackSigned good det loaded live back keyRows signV resume start link fun _ _ => ⟨t, h⟩⟩

/-! ## Helpers for `Pac.SameKey` -/

theorem sameKey_trans {s u v : State} (h1 : Pac.SameKey s u) (h2 : Pac.SameKey u v) :
    Pac.SameKey s v :=
  ⟨agree_comp h1.1 h2.1, agree_comp h1.2 h2.2⟩

theorem sameKey_signing {s u : State} (h : Pac.SameKey s u) (K : Pac.Signing (seeReset s).regs) :
    Pac.Signing (seeReset u).regs :=
  Pac.signing_keeps h.2 K

theorem sameKey_topBit {s u : State} (h : Pac.SameKey s u) :
    Pac.topBit u = Pac.topBit s := by
  unfold Pac.topBit
  rw [IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree h.1]

/-! ## Carrying a recorded run from `Claim.planOf` back to any larger plan -/

theorem recorded_ofPlan {p1 p2 : AccessPlan} {E : Env} {P : VA → Prop} {n : Nat} {s t : State}
    (sub : ∀ q op align, p1 q = some (op, align) → p2 q = some (op, align))
    (h : Recorded p1 E P n s t) : Recorded p2 E P n s t := by
  refine ⟨h.run, fun main k => ?_⟩
  obtain ⟨xs, ks, os, path, len, each⟩ := h.visits main k
  exact ⟨xs, ks, os, path, len, fun p mem =>
    let ⟨w, wk, op, align, row, ret⟩ := each p mem
    ⟨w, wk, op, align, sub _ op align row, ret⟩⟩

private theorem planSingle_sub {plan : AccessPlan} {E : Env} {f : Code}
    (placed : Layout.Placed plan E f.pc f.text f.width)
    {q : BitVec 64} {op : Listing.Op} {d : Nat}
    (h : Layout.plan (fun _ => f.pc) (fun _ => f.width) [f.text] q = some (op, d)) :
    plan q = some (op, d) := by
  simp only [Layout.plan] at h
  split at h
  · rename_i hit
    cases h
    have hp := placed.planAt _ hit.1
    rwa [← hit.2] at hp
  · cases h

theorem planOf_sub {plan : AccessPlan} {E : Env} : ∀ {fs : List Code},
    Loaded plan E fs →
    ∀ q op d, Claim.planOf fs q = some (op, d) → plan q = some (op, d)
  | [], _, _, _, _, h => nomatch h
  | [_], loaded, _, _, _, h => planSingle_sub loaded h
  | _ :: _ :: _, loaded, q, op, d, h => by
    simp only [Claim.planOf, KnownCall.both] at h
    cases hp : Layout.plan _ _ _ q with
    | some x =>
      rw [hp] at h
      change some x = some (op, d) at h
      cases h
      exact planSingle_sub loaded.1 hp
    | none =>
      rw [hp] at h
      change Claim.planOf _ q = some (op, d) at h
      exact planOf_sub loaded.2 q op d h

/-! ## Checking that all instructions of a list of functions preserve the signing key -/

/-- Decidable check that every instruction of one function leaves the signing key alone. -/
def codeKeysOk (c : Code) : Bool :=
  (List.range c.text.count).all fun i => Pac.keyCheck (c.text.op i).encode

/-- Decidable check that every instruction of all functions in `fs` leaves the signing key alone. -/
def allKeysOk (fs : List Code) : Bool :=
  fs.all codeKeysOk

private theorem planSingle_keys {f : Code} (ok : codeKeysOk f = true)
    {q : BitVec 64} {op : Listing.Op} {d : Nat}
    (h : Layout.plan (fun _ => f.pc) (fun _ => f.width) [f.text] q = some (op, d)) :
    Pac.KeyOk op.encode := by
  simp only [Layout.plan] at h
  split at h
  · rename_i hit
    cases h
    exact Pac.keyOk_of_check (List.all_eq_true.mp ok _ (List.mem_range.mpr hit.1))
  · cases h

theorem planOf_keys : ∀ {fs : List Code},
    allKeysOk fs = true →
    ∀ q op d, Claim.planOf fs q = some (op, d) → Pac.KeyOk op.encode
  | [], _, _, _, _, h => nomatch h
  | [f], ok, _, _, _, h => by
    simp only [allKeysOk, List.all_cons, List.all_nil, Bool.and_true] at ok
    exact planSingle_keys ok h
  | f :: g :: fs, ok, q, op, d, h => by
    rw [allKeysOk, List.all_cons, Bool.and_eq_true] at ok
    simp only [Claim.planOf, KnownCall.both] at h
    cases hp : Layout.plan _ _ _ q with
    | some x =>
      rw [hp] at h
      change some x = some (op, d) at h
      cases h
      exact planSingle_keys ok.1 hp
    | none =>
      rw [hp] at h
      change Claim.planOf _ q = some (op, d) at h
      exact planOf_keys (fs := g :: fs) ok.2 q op d h

private def keyFilterPlan (plan : AccessPlan) : AccessPlan :=
  fun q => match plan q with
    | some (op, d) => match Pac.keyCheck op.encode with | true => some (op, d) | false => none
    | none => none

/-- Carry `Pac.SameKey s` across any `RecordedContractN` path theorem of a function whose own
instructions leave the signing key alone (used when an unsigned caller reaches a signed callee,
so its `Paths.lean` does not mention `Pac.SameKey`). -/
theorem stepOwnKeepKey {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {pc a b : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
    {s u : State} {n : Nat} {P Q : State → Prop}
    (placed : Layout.Placed plan E pc t width)
    (keys : (List.range t.count).all (fun i => Pac.keyCheck (t.op i).encode) = true)
    (sign : Pac.Signing (seeReset s).regs)
    (cur : At E a u) (pre : P u) (key : Pac.SameKey s u)
    (body : ∀ (p : AccessPlan), Layout.Placed p E pc t width → RecordedContractN p E scope n a b P Q) :
    ∃ u', Run E n u u' ∧ At E b u' ∧ Q u' ∧ Pac.SameKey s u' ∧ Recorded plan E scope n u u' := by
  have filtPlaced : Layout.Placed (keyFilterPlan plan) E pc t width :=
    { code := placed.code
      planAt := fun i hi => by
        simp only [keyFilterPlan, placed.planAt i hi, List.all_eq_true.mp keys i (List.mem_range.mpr hi)]
      positive := placed.positive
      valid := placed.valid }
  obtain ⟨u', go, atB, q, logF⟩ := body (keyFilterPlan plan) filtPlaced u cur pre
  have filtKeys : ∀ q op d, keyFilterPlan plan q = some (op, d) → Pac.KeyOk op.encode := by
    intro q op d h
    unfold keyFilterPlan at h
    cases hp : plan q with
    | none => rw [hp] at h; cases h
    | some x =>
      rcases x with ⟨op', d'⟩
      rw [hp] at h; dsimp only at h
      cases hk : Pac.keyCheck op'.encode with
      | false => rw [hk] at h; cases h
      | true => rw [hk] at h; cases h; exact Pac.keyOk_of_check hk
  have filtSub : ∀ q op d, keyFilterPlan plan q = some (op, d) → plan q = some (op, d) := by
    intro q op d h
    unfold keyFilterPlan at h
    cases hp : plan q with
    | none => rw [hp] at h; cases h
    | some x =>
      rcases x with ⟨op', d'⟩
      rw [hp] at h; dsimp only at h
      cases hk : Pac.keyCheck op'.encode with
      | false => rw [hk] at h; cases h
      | true => rw [hk] at h; cases h; rfl
  have keyUU' := (Pac.SameKey.refl u).recorded (sameKey_signing key sign) filtKeys go logF
  exact ⟨u', go, atB, q, sameKey_trans key keyUU', recorded_ofPlan filtSub logF⟩

/-! ## Turning `WorksSigned` into `WorksAt` -/

theorem worksSignedAt {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg}
    {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    {plan : AccessPlan} {E : Env} {s : State}
    (h : WorksSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (canSign : Claim.CanSign s) :
    WorksAt [] f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value plan E s := by
  intro loaded good det start
  have h' := h plan E s loaded good det start canSign
  simpa only [List.append_nil] using h'

/-- Discharge a `WorksSigned` callee's `Claim.CanSign` at a `BL` site using `caller.resume` and `code_below_topBit`. -/
theorem worksSignedAt_call {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {s u : State} {out : StateSnap}
    {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (sign : Pac.Signing (seeReset s).regs) (cursor : At E (Layout.pc base t i) u) (key : Pac.SameKey s u)
    (cert : WorksSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (plan' : AccessPlan) (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v)
    (keyV : Pac.SameKey s v) :
    WorksAt [] f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value
      plan' (only E (f :: reaches) (Layout.pc base t i + 4#64)) v := by
  have hi1 : i + 1 < t.count := by
    simp only [Layout.callOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1
  obtain ⟨_, hNextCode⟩ := caller.resume hi1
  exact worksSignedAt cert ⟨sameKey_signing keyV sign, fun j hj => by
    rw [enter.regs.link]
    exact code_below_topBit cursor good hNextCode j (sameKey_topBit key ▸ sameKey_topBit keyV ▸ hj)⟩

/-! ## General call rule carrying `Pac.SameKey` -/

private theorem entry_since {E : Env} {target pc : BitVec 64} {s u v : State} {o : StateSnap}
    (enter : Entry E target pc u o v) (walk : Walks (seeReset s) (seeReset u)) :
    Entry E target pc s o v :=
  ⟨⟨enter.regs.cursor, walk.trans enter.regs.walks, enter.regs.sp, enter.regs.link, enter.regs.regs⟩,
    walk.trans enter.snap.1, enter.snap.2⟩

/-- General rule (like `PathCall.callWorksAt`) for a callee whose behavior at the call entry is given
by `WorksAt` for every plan, carrying `Pac.SameKey s` across BL and the callee.
Works for both `Works` and `WorksSigned` (including callees containing `PACIASP`/`AUTIASP`),
for `some steps` and `none`, and with extra read-only areas `more`. -/
theorem callWorksAtKeepKey {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {s u : State} {out : StateSnap}
    {more : List Area} {blocks : List Block} {arrays : List ArrayArg}
    {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (cert : ∀ (plan' : AccessPlan) (v : State),
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Pac.SameKey s v →
      WorksAt more f reaches blocks arrays inputs meet free18 kept
        answer results allowed stack steps value plan' (only E (f :: reaches) (Layout.pc base t i + 4#64)) v)
    (saves : kept ≤ 30) (still : ∀ c ∈ more, c.written = false) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys ∧
      ApartAll meet (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more))
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more) q → scope q) :
    ∃ v d w n,
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Pac.SameKey s v ∧
      (∀ m, steps.map (fun k => k v xs ys) = some m → n = m) ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) := by
  have hi : i < t.count := by
    simp only [Layout.callOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    omega
  obtain ⟨row, rw_, resume⟩ :=
    Layout.checkedCall caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) good ok live
  have here : atSnap u out u := ⟨.refl _, snap.2⟩
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row (Return.Prefix.start cursor here)
  have first : f.pc + f.text.entry = Layout.pc f.pc f.text 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v := by
    rw [← first]
    exact entry_since (PathCall.Entry.ofEntered ent) snap.1
  have keyV : Pac.SameKey s v := key.step sign (caller.code i hi) blKey cursor ent.run
  have signV : Pac.Signing (seeReset v).regs := sameKey_signing keyV sign
  let calleePlan : AccessPlan := Claim.planOf (f :: reaches)
  let E' : Env := only E (f :: reaches) (Layout.pc base t i + 4#64)
  have ownLoadedE : Loaded calleePlan E (f :: reaches) :=
    loaded_own_all (f :: reaches) fits plan E loaded
  have ownLoaded : Loaded calleePlan E' (f :: reaches) := Claim.only_loaded ownLoadedE
  have subPlan : ∀ q op d, calleePlan q = some (op, d) → plan q = some (op, d) :=
    planOf_sub loaded
  have keyRows : ∀ q op d, calleePlan q = some (op, d) → Pac.KeyOk op.encode :=
    planOf_keys keys
  obtain ⟨hSup, wide⟩ := given v enter
  have inst := cert calleePlan v enter keyV ownLoaded (only_safe_signed good back) (Claim.only_det det)
    (Claim.only_at live enter.regs.cursor) hSup.numbers xs hSup.structs ys hSup.rows hSup.permitted hSup.lent wide
  have liftPost : ∀ z,
      (∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
        answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
        OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more) V ∧
        BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2) →
      (∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
        answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
        OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
        BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2) := by
    rintro z ⟨g, V, last, saved, res, ranges, others, more'⟩
    refine ⟨g, V, last, saved, res, ranges, fun q far => others q fun a mem written => ?_, more'⟩
    rcases List.mem_append.mp (show a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more from mem) with mem | mem
    · exact far a mem written
    · exact absurd ((still a mem).symm.trans written) (by decide)
  cases steps with
  | some st =>
    have claimRet : Claim.Returns calleePlan E' v scope (st v xs ys) fun z =>
        (∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
          answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
          OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
          BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2) ∧
        Pac.SameKey v z := by
      intro low link
      obtain ⟨d, go, log, stop, done⟩ := inst low link
      have keyVD : Pac.SameKey v d := (Pac.SameKey.refl v).recorded signV keyRows go log
      exact ⟨d, go, log.widen (inside v enter), stop, liftPost d done, keyVD⟩
    obtain ⟨d, body, atNext, ⟨done, keyVD⟩, log⟩ :=
      comesBackSigned good det ownLoadedE live back keyRows signV resume enter.regs.cursor enter.regs.link claimRet
    obtain ⟨w, after, left⟩ := PathCall.Left.ofEnd enter rfl saves done
    refine ⟨v, d, w, st v xs ys, enter, keyV, (fun _ hm => Option.some.inj hm), ?_, ?_, atNext, after,
      sameKey_trans keyV keyVD, left⟩
    · rw [Nat.add_comm (st v xs ys) 1]
      exact ent.run.append body
    · rw [Nat.add_comm (st v xs ys) 1]
      exact ent.log.append (recorded_ofPlan subPlan log)
  | none =>
    have claimStop : Claim.Stops calleePlan E' v scope fun z =>
        (∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
          answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
          OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
          BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2) ∧
        Pac.SameKey v z := by
      intro low link
      obtain ⟨m, d, go, log, stop, done⟩ := inst low link
      have keyVD : Pac.SameKey v d := (Pac.SameKey.refl v).recorded signV keyRows go log
      exact ⟨m, d, go, log.widen (inside v enter), stop, liftPost d done, keyVD⟩
    obtain ⟨n, d, body, atNext, ⟨done, keyVD⟩, log⟩ :=
      comesBackSignedSome good det ownLoadedE live back keyRows signV resume enter.regs.cursor enter.regs.link claimStop
    obtain ⟨w, after, left⟩ := PathCall.Left.ofEnd enter rfl saves done
    refine ⟨v, d, w, n, enter, keyV, (fun _ hm => nomatch hm), ?_, ?_, atNext, after,
      sameKey_trans keyV keyVD, left⟩
    · rw [Nat.add_comm n 1]
      exact ent.run.append body
    · rw [Nat.add_comm n 1]
      exact ent.log.append (recorded_ofPlan subPlan log)

/-- Call a callee certified by `Works` while preserving `Pac.SameKey`. -/
theorem callWorksKeepKey {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {s u : State} {out : StateSnap}
    {blocks : List Block} {arrays : List ArrayArg}
    {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (cert : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (saves : kept ≤ 30) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n,
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Pac.SameKey s v ∧
      (∀ m, steps.map (fun k => k v xs ys) = some m → n = m) ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) :=
  callWorksAtKeepKey (more := []) caller good det loaded live ok back fits keys blKey sign cursor snap key
    (fun _ _ _ _ => PathCall.worksAt cert) saves (fun _ hm => nomatch hm) xs ys
    (fun v enter => let h := given v enter; ⟨h, by simpa only [List.append_nil] using h.apart⟩)
    (fun v enter q hq => inside v enter q (by simpa only [List.append_nil] using hq))

/-- Call a callee certified by `WorksSigned` while preserving `Pac.SameKey`.
The callee's `Claim.CanSign` at its entry is discharged automatically: `Pac.Signing` comes
from `Pac.SameKey` and the return address behind the `BL` has no bits from `Pac.topBit`
upward by `code_below_topBit` applied to `caller.resume`. -/
theorem callWorksSignedKeepKey {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    {f : Code} {reaches : List Code} {s u : State} {out : StateSnap}
    {blocks : List Block} {arrays : List ArrayArg}
    {inputs : List RegBits} {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, returnsToSigned c (Layout.pc base t i + 4#64) = true)
    (fits : allFit (f :: reaches) = true)
    (keys : allKeysOk (f :: reaches) = true)
    (blKey : Pac.KeyOk (t.words i))
    (sign : Pac.Signing (seeReset s).regs)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (key : Pac.SameKey s u)
    (cert : WorksSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (saves : kept ≤ 30) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w n,
      Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Pac.SameKey s v ∧
      (∀ m, steps.map (fun k => k v xs ys) = some m → n = m) ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ Pac.SameKey s d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) :=
  callWorksAtKeepKey (more := []) caller good det loaded live ok back fits keys blKey sign cursor snap key
    (worksSignedAt_call caller good ok sign cursor key cert)
    saves (fun _ hm => nomatch hm) xs ys
    (fun v enter => let h := given v enter; ⟨h, by simpa only [List.append_nil] using h.apart⟩)
    (fun v enter q hq => inside v enter q (by simpa only [List.append_nil] using hq))

end CertiFFI.Card.Entry.CallSafety.SignedCall
end
